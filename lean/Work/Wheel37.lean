import CapsGroup113
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1073bounds : List (ℕ × ℕ) := [(38355,5431),(38655,5474),(38970,5518),(39285,5562),(39705,5609),(40200,5666),(40710,5740),(41235,5812),(41760,5885),(42390,5962),(43065,6052),(43830,6149),(44700,6257),(45675,6380),(46770,6521),(47010,6549),(47250,6582),(47460,6614),(47670,6645),(47895,6673),(48000,6677),(48135,6705),(48420,6739),(48540,6755),(48675,6778),(48900,6813),(49170,6844),(49530,6885),(49890,6934),(50280,6984),(50790,7039),(51405,7111),(52050,7198),(52785,7289),(53505,7391),(54255,7491),(55110,7593),(56040,7717),(57135,7846),(58380,8001),(59475,8139)]
def c1073tree : CapTree := (.slab .leaf .leaf)
theorem c1073 : PaidIndex 37 1073 := by
  have sub : c1073bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps113u15.bounds)
  exact c1073tree.paid (domain := p113.wheel) (blocks := c1073bounds) (fun c h => Caps113u15.sound c (sub h)) 37 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(36780,5224),(36990,5254),(37290,5287),(37545,5330),(37830,5366),(38100,5404),(38430,5442),(38820,5491),(39195,5549),(39660,5597),(40200,5666),(40755,5745),(41385,5824),(42000,5914),(42690,6002),(43425,6101),(44310,6205),(45255,6328),(45270,6331),(45900,6405),(46350,6470),(46590,6495),(46620,6497),(47325,6597),(48090,6695),(48870,6807),(49785,6917),(49875,6931),(50385,6991),(50820,7043),(50940,7061),(51540,7129),(51615,7139),(52380,7236),(53175,7342),(53970,7453),(54900,7566),(55905,7696),(57030,7832)]
def c1074tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1074 : PaidIndex 37 1074 := by
  have sub : c1074bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps113u15.bounds)
  exact c1074tree.paid (domain := p113.wheel) (blocks := c1074bounds) (fun c h => Caps113u15.sound c (sub h)) 37 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(35680,5035),(36320,5117),(37090,5209),(37920,5317),(38850,5437),(39850,5571),(41020,5715),(42270,5883),(43520,6035),(43720,6062),(44140,6120),(44710,6193),(44820,6208),(45540,6303),(46370,6404),(47270,6522),(48330,6648),(49450,6798),(50670,6955),(52050,7124),(53610,7319),(54690,7462)]
def c1075tree : CapTree := (.slab .leaf .leaf)
theorem c1075 : PaidIndex 37 1075 := by
  have sub : c1075bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps113u10.bounds)
  exact c1075tree.paid (domain := p113.wheel) (blocks := c1075bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(34260,4842),(34890,4920),(35530,5010),(36180,5102),(36970,5195),(37870,5310),(38850,5437),(39920,5580),(41130,5732),(41670,5800),(42190,5870),(42450,5906),(42730,5943),(42910,5960),(43350,6018),(44050,6106),(44800,6205),(45660,6309),(46600,6432),(47650,6563),(48730,6711),(49950,6864),(51370,7036),(52450,7175)]
def c1076tree : CapTree := (.slab .leaf .leaf)
theorem c1076 : PaidIndex 37 1076 := by
  have sub : c1076bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps113u10.bounds)
  exact c1076tree.paid (domain := p113.wheel) (blocks := c1076bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(32810,4659),(33300,4719),(33890,4791),(34550,4875),(35250,4970),(35960,5071),(36790,5173),(37750,5293),(38810,5430),(39880,5577),(39930,5581),(40340,5627),(40780,5692),(41190,5742),(41280,5754),(41910,5824),(42510,5913),(43170,5997),(43950,6090),(44780,6201),(45700,6318),(46760,6448),(47950,6598),(49230,6765),(50300,6910)]
def c1077tree : CapTree := (.slab .leaf .leaf)
theorem c1077 : PaidIndex 37 1077 := by
  have sub : c1077bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps113u10.bounds)
  exact c1077tree.paid (domain := p113.wheel) (blocks := c1077bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(31900,4543),(32340,4594),(32810,4659),(33330,4725),(33970,4802),(34660,4893),(35410,4994),(36180,5102),(37100,5212),(38100,5344),(38830,5435),(39220,5486),(39240,5490),(39530,5524),(39620,5541),(40070,5598),(40570,5662),(41130,5732),(41740,5811),(42410,5898),(43140,5992),(43980,6096),(44910,6214),(45920,6345),(47040,6487),(48240,6638)]
def c1078tree : CapTree := (.slab .leaf .leaf)
theorem c1078 : PaidIndex 37 1078 := by
  have sub : c1078bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps113u10.bounds)
  exact c1078tree.paid (domain := p113.wheel) (blocks := c1078bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(31500,4484),(31900,4543),(32370,4600),(32910,4668),(33460,4745),(34130,4824),(34890,4920),(35640,5031),(36500,5140),(37520,5264),(38300,5366),(38470,5389),(38710,5418),(39110,5476),(39550,5528),(40050,5594),(40600,5664),(41190,5742),(41920,5826),(42680,5930),(43530,6036),(44420,6156),(45400,6282),(46570,6422),(46910,6473)]
def c1079tree : CapTree := (.slab .leaf .leaf)
theorem c1079 : PaidIndex 37 1079 := by
  have sub : c1079bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps113u10.bounds)
  exact c1079tree.paid (domain := p113.wheel) (blocks := c1079bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1079 (by decide +kernel)
def c1080bounds : List (ℕ × ℕ) := [(30240,4322),(30640,4373),(31120,4431),(31570,4500),(32090,4565),(32680,4641),(33330,4725),(34110,4820),(34990,4934),(35850,5060),(36750,5166),(36920,5185),(37100,5212),(37490,5263),(37920,5317),(37940,5322),(38390,5380),(38900,5445),(39460,5519),(40070,5598),(40740,5683),(41520,5779),(42350,5890),(43230,6007),(44260,6133),(45370,6279),(46260,6388)]
def c1080tree : CapTree := (.slab .leaf .leaf)
theorem c1080 : PaidIndex 37 1080 := by
  have sub : c1080bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps113u10.bounds)
  exact c1080tree.paid (domain := p113.wheel) (blocks := c1080bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(28950,4158),(29260,4194),(29560,4239),(29940,4282),(30320,4337),(30800,4392),(31350,4462),(31890,4542),(32520,4619),(33230,4711),(34060,4813),(34990,4934),(35220,4966),(35460,5004),(35720,5037),(35940,5067),(35990,5075),(36300,5112),(36420,5129),(36690,5157),(37100,5212),(37550,5271),(38030,5335),(38550,5402),(39160,5477),(39820,5564),(40530,5655),(41310,5759),(42180,5867),(43140,5992),(44220,6129),(44370,6148)]
def c1081tree : CapTree := (.slab .leaf .leaf)
theorem c1081 : PaidIndex 37 1081 := by
  have sub : c1081bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps113u10.bounds)
  exact c1081tree.paid (domain := p113.wheel) (blocks := c1081bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(27840,4008),(28150,4045),(28450,4090),(28780,4134),(29180,4183),(29610,4240),(30110,4303),(30660,4376),(31260,4455),(31900,4543),(32610,4636),(33440,4740),(33780,4782),(34070,4815),(34360,4856),(34370,4858),(34690,4897),(34950,4933),(35070,4945),(35430,4998),(35790,5048),(36180,5102),(36690,5157),(37210,5229),(37840,5304),(38500,5393),(39230,5488),(40000,5592),(40890,5702),(41930,5828),(42550,5919)]
def c1082tree : CapTree := (.slab .leaf .leaf)
theorem c1082 : PaidIndex 37 1082 := by
  have sub : c1082bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps113u10.bounds)
  exact c1082tree.paid (domain := p113.wheel) (blocks := c1082bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(26800,3862),(27110,3908),(27430,3954),(27770,3999),(28170,4049),(28590,4108),(29030,4169),(29540,4234),(30120,4305),(30820,4393),(31550,4495),(32370,4600),(32390,4604),(32590,4633),(32820,4661),(33090,4693),(33300,4719),(33390,4733),(33550,4752),(33750,4776),(34140,4827),(34610,4883),(35110,4949),(35580,5020),(36080,5089),(36720,5161),(37380,5250),(38100,5344),(38940,5449),(39840,5568),(40810,5697)]
def c1083tree : CapTree := (.slab .leaf .leaf)
theorem c1083 : PaidIndex 37 1083 := by
  have sub : c1083bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps113u10.bounds)
  exact c1083tree.paid (domain := p113.wheel) (blocks := c1083bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(25630,3715),(25890,3743),(26140,3781),(26460,3817),(26810,3864),(27150,3915),(27510,3965),(27910,4018),(28380,4076),(28830,4143),(29350,4210),(29970,4286),(30660,4376),(31090,4427),(31250,4454),(31460,4477),(31640,4506),(31820,4530),(32060,4558),(32200,4578),(32310,4591),(32560,4628),(32890,4664),(33240,4712),(33640,4761),(34100,4818),(34620,4885),(35160,4957),(35720,5037),(36320,5117),(37010,5203),(37800,5301),(38670,5415),(39130,5477)]
def c1084tree : CapTree := (.slab .leaf .leaf)
theorem c1084 : PaidIndex 37 1084 := by
  have sub : c1084bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps113u10.bounds)
  exact c1084tree.paid (domain := p113.wheel) (blocks := c1084bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(24700,3585),(24930,3622),(25200,3657),(25500,3696),(25880,3741),(26300,3797),(26760,3859),(27220,3925),(27720,3991),(28320,4067),(28930,4155),(29650,4244),(29830,4268),(30000,4292),(30190,4317),(30400,4344),(30450,4349),(30640,4373),(30900,4409),(30910,4412),(31210,4445),(31520,4491),(31860,4536),(32270,4584),(32690,4643),(33180,4701),(33740,4773),(34350,4854),(35050,4942),(35770,5044),(36590,5146),(37520,5264),(37530,5266)]
def c1085tree : CapTree := (.slab .leaf .leaf)
theorem c1085 : PaidIndex 37 1085 := by
  have sub : c1085bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps113u10.bounds)
  exact c1085tree.paid (domain := p113.wheel) (blocks := c1085bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1085 (by decide +kernel)
def c1086bounds : List (ℕ × ℕ) := [(24340,3538),(24580,3570),(24870,3606),(25140,3649),(25430,3688),(25770,3731),(26140,3781),(26600,3835),(27090,3903),(27600,3974),(28170,4049),(28770,4131),(29350,4210),(29420,4220),(29450,4222),(29550,4236),(29660,4245),(29720,4252),(29860,4275),(30050,4296),(30240,4322),(30460,4351),(30720,4382),(30990,4419),(31290,4459),(31590,4502),(31920,4545),(32310,4591),(32720,4649),(33210,4706),(33760,4778),(34370,4858),(35070,4945),(35780,5046),(35990,5075)]
def c1086tree : CapTree := (.slab .leaf .leaf)
theorem c1086 : PaidIndex 37 1086 := by
  have sub : c1086bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps113u10.bounds)
  exact c1086tree.paid (domain := p113.wheel) (blocks := c1086bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(23680,3448),(23870,3476),(24100,3506),(24360,3540),(24660,3578),(24930,3622),(25230,3660),(25570,3705),(25940,3755),(26420,3810),(26890,3880),(27400,3950),(27990,4025),(28530,4099),(28600,4110),(28670,4120),(28760,4130),(28830,4143),(28920,4152),(29010,4164),(29120,4179),(29260,4194),(29380,4214),(29530,4232),(29730,4254),(29940,4282),(30170,4312),(30420,4346),(30720,4382),(31050,4425),(31420,4472),(31800,4527),(32220,4579),(32680,4641),(33210,4706),(33860,4784),(34560,4877),(35300,4979),(35490,5008)]
def c1087tree : CapTree := (.slab .leaf .leaf)
theorem c1087 : PaidIndex 37 1087 := by
  have sub : c1087bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps113u10.bounds)
  exact c1087tree.paid (domain := p113.wheel) (blocks := c1087bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(22730,3324),(22910,3350),(23130,3377),(23380,3408),(23670,3446),(23980,3489),(24330,3535),(24700,3585),(25090,3641),(25540,3698),(26020,3765),(26600,3835),(27200,3920),(27400,3950),(27480,3960),(27590,3973),(27670,3988),(27770,3999),(27840,4008),(27900,4015),(28020,4032),(28180,4051),(28360,4074),(28470,4092),(28530,4099),(28690,4123),(28890,4148),(29090,4176),(29320,4204),(29560,4239),(29850,4272),(30180,4315),(30560,4363),(30980,4417),(31470,4479),(32010,4549),(32560,4628),(33210,4706),(33960,4800),(34520,4871)]
def c1088tree : CapTree := (.slab .leaf .leaf)
theorem c1088 : PaidIndex 37 1088 := by
  have sub : c1088bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps113u10.bounds)
  exact c1088tree.paid (domain := p113.wheel) (blocks := c1088bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(21810,3201),(21990,3223),(22180,3250),(22380,3277),(22650,3308),(22900,3348),(23180,3384),(23540,3426),(23880,3479),(24270,3529),(24710,3587),(25170,3652),(25680,3718),(26290,3795),(26330,3801),(26460,3817),(26600,3835),(26740,3855),(26880,3876),(26950,3886),(27040,3897),(27200,3920),(27330,3942),(27480,3960),(27650,3984),(27840,4008),(28080,4036),(28350,4071),(28600,4110),(28840,4146),(29170,4181),(29480,4228),(29850,4272),(30270,4326),(30750,4387),(31260,4455),(31820,4530),(32480,4613),(33100,4695)]
def c1089tree : CapTree := (.slab .leaf .leaf)
theorem c1089 : PaidIndex 37 1089 := by
  have sub : c1089bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps113u10.bounds)
  exact c1089tree.paid (domain := p113.wheel) (blocks := c1089bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(20980,3083),(21190,3106),(21390,3140),(21590,3170),(21800,3199),(22050,3231),(22330,3268),(22650,3308),(22980,3357),(23350,3406),(23730,3458),(24210,3516),(24710,3587),(25200,3657),(25230,3660),(25240,3663),(25270,3668),(25300,3673),(25330,3677),(25380,3682),(25440,3689),(25540,3698),(25620,3712),(25700,3724),(25800,3735),(25870,3739),(25910,3749),(26020,3765),(26140,3781),(26230,3792),(26320,3799),(26530,3826),(26740,3855),(26950,3886),(27180,3917),(27410,3951),(27650,3984),(27910,4018),(28250,4057),(28580,4106),(28920,4152),(29320,4204),(29790,4262),(30290,4330),(30870,4402),(31500,4484),(31750,4521)]
def c1090tree : CapTree := (.slab .leaf .leaf)
theorem c1090 : PaidIndex 37 1090 := by
  have sub : c1090bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps113u10.bounds)
  exact c1090tree.paid (domain := p113.wheel) (blocks := c1090bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1090 (by decide +kernel)
def c1091bounds : List (ℕ × ℕ) := [(20070,2963),(20190,2978),(20290,2993),(20380,3010),(20500,3023),(20620,3040),(20800,3059),(21000,3086),(21250,3116),(21490,3153),(21710,3187),(21980,3221),(22270,3261),(22580,3304),(22910,3350),(23310,3397),(23730,3458),(24200,3514),(24230,3521),(24250,3526),(24270,3529),(24280,3531),(24290,3533),(24330,3535),(24360,3540),(24400,3545),(24440,3550),(24470,3556),(24520,3560),(24570,3568),(24630,3575),(24680,3583),(24730,3591),(24750,3594),(24800,3599),(24880,3609),(24920,3620),(24940,3626),(24970,3629),(25030,3634),(25110,3642),(25170,3652),(25240,3663),(25300,3673),(25380,3682),(25460,3692),(25570,3705),(25690,3721),(25850,3738),(25990,3762),(26140,3781),(26350,3804),(26580,3833),(26820,3867),(27090,3903),(27330,3942),(27610,3977),(27910,4018),(28270,4061),(28630,4113),(29010,4164),(29450,4222),(29970,4286),(30450,4349)]
def c1091tree : CapTree := (.slab .leaf .leaf)
theorem c1091 : PaidIndex 37 1091 := by
  have sub : c1091bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps113u10.bounds)
  exact c1091tree.paid (domain := p113.wheel) (blocks := c1091bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(19270,2854),(19360,2866),(19450,2878),(19570,2891),(19680,2909),(19820,2927),(19950,2946),(20090,2966),(20250,2986),(20410,3011),(20600,3035),(20820,3063),(21040,3095),(21330,3129),(21600,3172),(21900,3212),(22260,3257),(22660,3310),(23080,3370),(23420,3413),(23580,3431),(23680,3448),(23940,3486),(24120,3507),(24160,3512),(24250,3526),(24580,3570),(24920,3620),(25280,3670),(25630,3715),(25690,3721),(25850,3738),(26060,3770),(26150,3783),(26330,3801),(26560,3830),(26620,3840),(26940,3883),(27240,3929),(27590,3973),(27980,4024),(28400,4081),(28820,4140),(29200,4188)]
def c1092tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1092 : PaidIndex 37 1092 := by
  have sub : c1092bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps113u10.bounds)
  exact c1092tree.paid (domain := p113.wheel) (blocks := c1092bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(18510,2748),(18560,2757),(18640,2766),(18700,2778),(18760,2786),(18810,2796),(18930,2803),(19020,2820),(19140,2833),(19260,2852),(19410,2870),(19580,2893),(19740,2916),(19920,2942),(20100,2968),(20290,2993),(20500,3023),(20770,3055),(21040,3095),(21360,3135),(21690,3183),(22050,3231),(22410,3284),(22590,3306),(22820,3333),(22850,3340),(23070,3367),(23190,3386),(23340,3403),(23660,3444),(24000,3492),(24390,3541),(24620,3573),(24760,3597),(24800,3599),(24910,3618),(25090,3641),(25230,3660),(25260,3666),(25460,3692),(25480,3694),(25690,3721),(25940,3755),(26200,3790),(26550,3828),(26890,3880),(27240,3929),(27630,3980),(28000,4028)]
def c1093tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1093 : PaidIndex 37 1093 := by
  have sub : c1093bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps113u10.bounds)
  exact c1093tree.paid (domain := p113.wheel) (blocks := c1093bounds) (fun c h => Caps113u10.sound c (sub h)) 37 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(17736,2591),(17764,2594),(17796,2598),(17836,2603),(17900,2609),(17964,2617),(18028,2626),(18112,2637),(18188,2649),(18276,2660),(18380,2673),(18504,2688),(18624,2705),(18760,2724),(18884,2744),(18996,2762),(19184,2778),(19356,2806),(19504,2831),(19688,2853),(19896,2880),(20128,2910),(20356,2944),(20612,2977),(20924,3015),(21280,3060),(21660,3111),(22064,3168),(22512,3227),(22992,3293),(23580,3363),(24260,3449),(24988,3548),(25768,3655),(26624,3769),(26852,3799)]
def c1094tree : CapTree := .leaf
theorem c1094 : PaidIndex 37 1094 := by
  have sub : c1094bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps113u4.bounds)
  exact c1094tree.paid (domain := p113.wheel) (blocks := c1094bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1094 (by decide +kernel)
def c1095bounds : List (ℕ × ℕ) := [(17404,2543),(17820,2601),(18296,2663),(18840,2734),(19416,2814),(20076,2901),(20808,3000),(20836,3005),(21228,3054),(21360,3071),(21660,3111),(22128,3175),(22604,3243),(23168,3313),(23832,3396),(24584,3493),(25356,3603),(25752,3654)]
def c1095tree : CapTree := (.slab .leaf .leaf)
theorem c1095 : PaidIndex 37 1095 := by
  have sub : c1095bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps113u4.bounds)
  exact c1095tree.paid (domain := p113.wheel) (blocks := c1095bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(16672,2448),(17040,2496),(17460,2551),(17928,2615),(18484,2685),(19060,2768),(19700,2855),(19952,2890),(20268,2931),(20400,2951),(20500,2962),(20612,2977),(21032,3028),(21480,3089),(21980,3155),(22520,3229),(23148,3308),(23848,3400),(24652,3503),(24696,3510)]
def c1096tree : CapTree := (.slab .leaf .leaf)
theorem c1096 : PaidIndex 37 1096 := by
  have sub : c1096bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps113u4.bounds)
  exact c1096tree.paid (domain := p113.wheel) (blocks := c1096bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1096 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩,⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩,⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩,⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩,⟨1095, c1095⟩,⟨1096, c1096⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1097bounds : List (ℕ × ℕ) := [(16000,2356),(16348,2401),(16708,2453),(17128,2507),(17600,2570),(18140,2641),(18752,2722),(19184,2778),(19416,2814),(19464,2824),(19676,2853),(19800,2865),(20152,2914),(20540,2966),(20992,3023),(21480,3089),(22012,3162),(22592,3240),(23260,3325),(23684,3377)]
def c1097tree : CapTree := (.slab .leaf .leaf)
theorem c1097 : PaidIndex 37 1097 := by
  have sub : c1097bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps113u4.bounds)
  exact c1097tree.paid (domain := p113.wheel) (blocks := c1097bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(15340,2268),(15664,2307),(16000,2356),(16392,2407),(16828,2466),(17316,2531),(17848,2605),(18384,2674),(18484,2685),(18652,2712),(18884,2744),(18932,2752),(19272,2793),(19620,2843),(20032,2895),(20424,2955),(20916,3013),(21460,3086),(22056,3166),(22712,3254),(22716,3255)]
def c1098tree : CapTree := (.slab .leaf .leaf)
theorem c1098 : PaidIndex 37 1098 := by
  have sub : c1098bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps113u4.bounds)
  exact c1098tree.paid (domain := p113.wheel) (blocks := c1098bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(14748,2187),(15012,2226),(15332,2266),(15708,2314),(16104,2370),(16560,2431),(17072,2500),(17644,2575),(17652,2577),(17912,2612),(18128,2638),(18216,2652),(18564,2697),(18908,2748),(19308,2799),(19728,2858),(20200,2921),(20744,2990),(21360,3071),(21784,3130)]
def c1099tree : CapTree := (.slab .leaf .leaf)
theorem c1099 : PaidIndex 37 1099 := by
  have sub : c1099bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps113u4.bounds)
  exact c1099tree.paid (domain := p113.wheel) (blocks := c1099bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(14368,2132),(14644,2172),(14928,2214),(15264,2256),(15672,2308),(16104,2370),(16596,2435),(17140,2509),(17148,2510),(17396,2543),(17404,2543),(17684,2581),(18000,2622),(18340,2669),(18736,2720),(19184,2778),(19628,2845),(20132,2911),(20700,2986),(20892,3013)]
def c1100tree : CapTree := (.slab .leaf .leaf)
theorem c1100 : PaidIndex 37 1100 := by
  have sub : c1100bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps113u4.bounds)
  exact c1100tree.paid (domain := p113.wheel) (blocks := c1100bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(14172,2104),(14440,2143),(14724,2183),(15012,2226),(15360,2270),(15760,2323),(16200,2382),(16684,2450),(16888,2476),(16928,2483),(17092,2504),(17348,2535),(17640,2573),(17932,2616),(18272,2659),(18640,2709),(19008,2763),(19448,2819),(19920,2884),(20316,2940)]
def c1101tree : CapTree := (.slab .leaf .leaf)
theorem c1101 : PaidIndex 37 1101 := by
  have sub : c1101bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps113u4.bounds)
  exact c1101tree.paid (domain := p113.wheel) (blocks := c1101bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(13620,2029),(13896,2067),(14204,2109),(14520,2156),(14868,2204),(15264,2256),(15720,2316),(16216,2386),(16440,2414),(16672,2448),(16700,2452),(16924,2482),(17240,2520),(17584,2567),(17964,2617),(18416,2675),(18868,2742),(19384,2809),(19932,2886),(20036,2896)]
def c1102tree : CapTree := (.slab .leaf .leaf)
theorem c1102 : PaidIndex 37 1102 := by
  have sub : c1102bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps113u4.bounds)
  exact c1102tree.paid (domain := p113.wheel) (blocks := c1102bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(13032,1950),(13236,1979),(13480,2010),(13740,2047),(14024,2086),(14364,2130),(14704,2181),(15060,2232),(15488,2287),(15532,2291),(15696,2313),(15868,2338),(15948,2352),(16028,2358),(16048,2363),(16244,2390),(16472,2419),(16708,2453),(16968,2487),(17288,2527),(17644,2575),(18032,2628),(18496,2686),(18956,2755),(19212,2785)]
def c1103tree : CapTree := (.slab .leaf .leaf)
theorem c1103 : PaidIndex 37 1103 := by
  have sub : c1103bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps113u4.bounds)
  exact c1103tree.paid (domain := p113.wheel) (blocks := c1103bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1103 (by decide +kernel)
def c1104bounds : List (ℕ × ℕ) := [(12500,1877),(12684,1902),(12904,1930),(13144,1964),(13384,2000),(13680,2037),(14000,2082),(14364,2130),(14740,2186),(14860,2203),(14948,2218),(15052,2231),(15156,2243),(15192,2246),(15336,2267),(15384,2272),(15520,2289),(15720,2316),(15920,2346),(16156,2376),(16416,2411),(16684,2450),(16980,2490),(17332,2534),(17712,2587),(18160,2644),(18428,2677)]
def c1104tree : CapTree := (.slab .leaf .leaf)
theorem c1104 : PaidIndex 37 1104 := by
  have sub : c1104bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps113u4.bounds)
  exact c1104tree.paid (domain := p113.wheel) (blocks := c1104bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(12052,1812),(12276,1843),(12500,1877),(12760,1912),(13036,1951),(13356,1994),(13696,2042),(14080,2094),(14324,2125),(14468,2148),(14496,2153),(14604,2169),(14764,2188),(14784,2190),(14944,2217),(15148,2241),(15384,2272),(15664,2307),(15932,2349),(16244,2390),(16600,2436),(16980,2490),(17436,2547),(17672,2580)]
def c1105tree : CapTree := (.slab .leaf .leaf)
theorem c1105 : PaidIndex 37 1105 := by
  have sub : c1105bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps113u4.bounds)
  exact c1105tree.paid (domain := p113.wheel) (blocks := c1105bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(11552,1745),(11724,1771),(11928,1796),(12188,1829),(12448,1868),(12740,1907),(13064,1953),(13408,2003),(13716,2045),(13816,2056),(13860,2061),(14016,2084),(14172,2104),(14188,2107),(14376,2133),(14564,2162),(14784,2190),(15000,2223),(15252,2255),(15552,2293),(15868,2338),(16216,2386),(16608,2438),(16948,2485)]
def c1106tree : CapTree := (.slab .leaf .leaf)
theorem c1106 : PaidIndex 37 1106 := by
  have sub : c1106bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps113u4.bounds)
  exact c1106tree.paid (domain := p113.wheel) (blocks := c1106bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(11068,1678),(11204,1699),(11368,1720),(11552,1745),(11732,1773),(11944,1801),(12212,1834),(12488,1875),(12808,1917),(13148,1965),(13156,1966),(13240,1980),(13356,1994),(13484,2011),(13552,2020),(13600,2027),(13624,2030),(13768,2051),(13948,2073),(14124,2100),(14336,2127),(14540,2159),(14772,2188),(15004,2224),(15276,2259),(15584,2300),(15924,2347),(16252,2391)]
def c1107tree : CapTree := (.slab .leaf .leaf)
theorem c1107 : PaidIndex 37 1107 := by
  have sub : c1107bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps113u4.bounds)
  exact c1107tree.paid (domain := p113.wheel) (blocks := c1107bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(10928,1659),(11084,1681),(11256,1705),(11440,1732),(11640,1759),(11900,1791),(12196,1831),(12500,1877),(12844,1923),(12980,1943),(13056,1953),(13096,1959),(13200,1975),(13344,1991),(13500,2014),(13680,2037),(13872,2064),(14076,2092),(14320,2124),(14552,2161),(14812,2196),(15068,2235),(15400,2274),(15588,2301)]
def c1108tree : CapTree := (.slab .leaf .leaf)
theorem c1108 : PaidIndex 37 1108 := by
  have sub : c1108bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps113u4.bounds)
  exact c1108tree.paid (domain := p113.wheel) (blocks := c1108bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(10680,1621),(10852,1650),(11064,1677),(11288,1710),(11536,1744),(11812,1783),(12120,1824),(12480,1873),(12668,1899),(12816,1919),(12876,1928),(12964,1942),(13148,1965),(13352,1993),(13584,2023),(13836,2059),(14104,2097),(14408,2138),(14732,2184),(15060,2232),(15372,2271)]
def c1109tree : CapTree := (.slab .leaf .leaf)
theorem c1109 : PaidIndex 37 1109 := by
  have sub : c1109bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps113u4.bounds)
  exact c1109tree.paid (domain := p113.wheel) (blocks := c1109bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1109 (by decide +kernel)
def c1110bounds : List (ℕ × ℕ) := [(10220,1559),(10376,1580),(10568,1604),(10756,1634),(10964,1663),(11184,1695),(11424,1728),(11700,1766),(12040,1809),(12112,1823),(12240,1837),(12348,1855),(12396,1862),(12472,1872),(12528,1883),(12608,1891),(12760,1912),(12940,1935),(13128,1962),(13344,1991),(13584,2023),(13844,2060),(14116,2099),(14428,2141),(14772,2188),(14948,2218)]
def c1110tree : CapTree := (.slab .leaf .leaf)
theorem c1110 : PaidIndex 37 1110 := by
  have sub : c1110bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps113u4.bounds)
  exact c1110tree.paid (domain := p113.wheel) (blocks := c1110bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(9848,1505),(9988,1529),(10152,1551),(10360,1577),(10588,1609),(10828,1644),(11088,1682),(11376,1722),(11632,1758),(11704,1767),(11728,1772),(11844,1787),(11980,1804),(12024,1809),(12120,1824),(12292,1845),(12472,1872),(12672,1900),(12904,1930),(13156,1966),(13424,2004),(13716,2045),(14044,2089),(14336,2127)]
def c1111tree : CapTree := (.slab .leaf .leaf)
theorem c1111 : PaidIndex 37 1111 := by
  have sub : c1111bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps113u4.bounds)
  exact c1111tree.paid (domain := p113.wheel) (blocks := c1111bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(9424,1449),(9568,1468),(9744,1490),(9948,1518),(10132,1549),(10368,1578),(10632,1615),(10900,1656),(11140,1692),(11200,1698),(11232,1702),(11340,1716),(11440,1732),(11536,1744),(11544,1745),(11568,1748),(11704,1767),(11848,1788),(12048,1810),(12256,1840),(12472,1872),(12700,1905),(12956,1940),(13236,1979),(13580,2022),(13748,2049)]
def c1112tree : CapTree := (.slab .leaf .leaf)
theorem c1112 : PaidIndex 37 1112 := by
  have sub : c1112bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps113u4.bounds)
  exact c1112tree.paid (domain := p113.wheel) (blocks := c1112bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(9036,1396),(9156,1412),(9288,1430),(9436,1451),(9608,1474),(9812,1501),(10016,1533),(10272,1565),(10572,1605),(10720,1629),(10820,1642),(10884,1652),(10912,1658),(11040,1672),(11080,1681),(11136,1690),(11260,1706),(11400,1725),(11564,1747),(11728,1772),(11928,1796),(12184,1828),(12436,1867),(12700,1905),(13012,1946),(13184,1973)]
def c1113tree : CapTree := (.slab .leaf .leaf)
theorem c1113 : PaidIndex 37 1113 := by
  have sub : c1113bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps113u4.bounds)
  exact c1113tree.paid (domain := p113.wheel) (blocks := c1113bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(8724,1347),(8868,1370),(9000,1392),(9160,1413),(9336,1438),(9552,1466),(9808,1500),(10080,1540),(10324,1571),(10408,1583),(10444,1590),(10584,1607),(10632,1615),(10724,1630),(10884,1652),(11060,1676),(11240,1703),(11432,1731),(11648,1761),(11920,1794),(12228,1836),(12528,1883),(12644,1897)]
def c1114tree : CapTree := (.slab .leaf .leaf)
theorem c1114 : PaidIndex 37 1114 := by
  have sub : c1114bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps113u4.bounds)
  exact c1114tree.paid (domain := p113.wheel) (blocks := c1114bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1114 (by decide +kernel)
def c1115bounds : List (ℕ × ℕ) := [(8336,1295),(8448,1309),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9160,1413),(9340,1439),(9560,1467),(9816,1502),(9888,1509),(9964,1523),(10052,1535),(10084,1542),(10120,1548),(10204,1558),(10220,1559),(10348,1574),(10472,1594),(10624,1613),(10772,1637),(10928,1659),(11088,1682),(11268,1708),(11464,1736),(11700,1766),(11952,1802),(12128,1827)]
def c1115tree : CapTree := (.slab .leaf .leaf)
theorem c1115 : PaidIndex 37 1115 := by
  have sub : c1115bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps113u4.bounds)
  exact c1115tree.paid (domain := p113.wheel) (blocks := c1115bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(8040,1251),(8152,1269),(8272,1287),(8412,1306),(8600,1328),(8800,1358),(8984,1389),(9212,1418),(9456,1454),(9464,1455),(9548,1465),(9644,1478),(9756,1492),(9796,1499),(9900,1511),(10016,1533),(10152,1551),(10328,1572),(10516,1599),(10716,1627),(10928,1659),(11140,1692),(11400,1725),(11628,1758)]
def c1116tree : CapTree := (.slab .leaf .leaf)
theorem c1116 : PaidIndex 37 1116 := by
  have sub : c1116bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps113u4.bounds)
  exact c1116tree.paid (domain := p113.wheel) (blocks := c1116bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(7704,1202),(7828,1218),(7948,1237),(8072,1256),(8204,1276),(8344,1297),(8520,1319),(8724,1347),(8932,1379),(9064,1399),(9100,1405),(9144,1411),(9156,1412),(9212,1418),(9272,1428),(9336,1438),(9400,1445),(9420,1448),(9520,1461),(9636,1476),(9768,1494),(9932,1515),(10080,1540),(10248,1563),(10440,1589),(10672,1619),(10896,1655),(11136,1690),(11152,1693)]
def c1117tree : CapTree := (.slab .leaf .leaf)
theorem c1117 : PaidIndex 37 1117 := by
  have sub : c1117bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps113u4.bounds)
  exact c1117tree.paid (domain := p113.wheel) (blocks := c1117bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(7360,1159),(7460,1167),(7580,1183),(7704,1202),(7844,1222),(7992,1244),(8144,1268),(8324,1292),(8528,1320),(8724,1347),(8760,1353),(8796,1357),(8860,1368),(8916,1377),(8976,1387),(8984,1389),(9024,1395),(9036,1396),(9120,1406),(9216,1419),(9320,1434),(9432,1450),(9560,1467),(9728,1487),(9904,1513),(10080,1540),(10296,1568),(10548,1602),(10696,1624)]
def c1118tree : CapTree := (.slab .leaf .leaf)
theorem c1118 : PaidIndex 37 1118 := by
  have sub : c1118bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps113u4.bounds)
  exact c1118tree.paid (domain := p113.wheel) (blocks := c1118bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1118 (by decide +kernel)
def c1119bounds : List (ℕ × ℕ) := [(7096,1118),(7180,1130),(7264,1143),(7348,1157),(7480,1170),(7628,1191),(7800,1215),(7984,1242),(8184,1272),(8372,1298),(8404,1304),(8444,1308),(8520,1319),(8616,1331),(8660,1337),(8720,1346),(8824,1362),(8932,1379),(9032,1395),(9144,1411),(9280,1429),(9432,1450),(9608,1474),(9812,1501),(10016,1533),(10260,1565)]
def c1119tree : CapTree := (.slab .leaf .leaf)
theorem c1119 : PaidIndex 37 1119 := by
  have sub : c1119bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps113u4.bounds)
  exact c1119tree.paid (domain := p113.wheel) (blocks := c1119bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(6844,1079),(6944,1095),(7056,1111),(7168,1129),(7288,1147),(7428,1166),(7620,1189),(7832,1219),(8040,1251),(8048,1253),(8104,1262),(8184,1272),(8256,1284),(8288,1288),(8312,1291),(8340,1296),(8448,1309),(8572,1326),(8712,1345),(8856,1367),(8988,1390),(9144,1411),(9324,1435),(9528,1463),(9768,1494),(9836,1505)]
def c1120tree : CapTree := (.slab .leaf .leaf)
theorem c1120 : PaidIndex 37 1120 := by
  have sub : c1120bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps113u4.bounds)
  exact c1120tree.paid (domain := p113.wheel) (blocks := c1120bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1120 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩,⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩,⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩,⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩,⟨1119, c1119⟩,⟨1120, c1120⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1121bounds : List (ℕ × ℕ) := [(6556,1037),(6628,1049),(6724,1061),(6812,1076),(6908,1090),(7012,1106),(7116,1122),(7236,1139),(7352,1158),(7516,1177),(7704,1202),(7760,1209),(7828,1218),(7896,1229),(7920,1232),(7968,1240),(7980,1242),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9160,1413),(9336,1438),(9436,1451)]
def c1121tree : CapTree := (.slab .leaf .leaf)
theorem c1121 : PaidIndex 37 1121 := by
  have sub : c1121bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps113u4.bounds)
  exact c1121tree.paid (domain := p113.wheel) (blocks := c1121bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(6396,1013),(6484,1028),(6576,1042),(6680,1057),(6792,1073),(6916,1091),(7056,1111),(7200,1133),(7348,1157),(7500,1173),(7572,1181),(7576,1182),(7652,1194),(7656,1195),(7720,1206),(7804,1217),(7896,1229),(7992,1244),(8080,1259),(8188,1273),(8304,1290),(8448,1309),(8616,1331),(8800,1358),(8976,1387),(9048,1397)]
def c1122tree : CapTree := (.slab .leaf .leaf)
theorem c1122 : PaidIndex 37 1122 := by
  have sub : c1122bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps113u4.bounds)
  exact c1122tree.paid (domain := p113.wheel) (blocks := c1122bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(6300,1001),(6396,1013),(6484,1028),(6576,1042),(6680,1057),(6796,1074),(6936,1093),(7080,1115),(7232,1138),(7360,1159),(7392,1161),(7404,1163),(7428,1166),(7452,1167),(7488,1171),(7572,1181),(7652,1194),(7728,1207),(7832,1219),(7940,1235),(8040,1251),(8144,1268),(8256,1284),(8400,1302),(8560,1325),(8744,1350),(8800,1358)]
def c1123tree : CapTree := (.slab .leaf .leaf)
theorem c1123 : PaidIndex 37 1123 := by
  have sub : c1123bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps113u4.bounds)
  exact c1123tree.paid (domain := p113.wheel) (blocks := c1123bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(6044,964),(6120,975),(6208,987),(6300,1001),(6412,1016),(6540,1034),(6668,1055),(6808,1075),(6972,1098),(7084,1116),(7112,1121),(7132,1124),(7144,1125),(7180,1130),(7208,1136),(7240,1140),(7268,1145),(7312,1150),(7348,1157),(7392,1161),(7468,1169),(7572,1181),(7672,1198),(7788,1214),(7920,1232),(8048,1253),(8188,1273),(8336,1295),(8520,1319),(8676,1340)]
def c1124tree : CapTree := (.slab .leaf .leaf)
theorem c1124 : PaidIndex 37 1124 := by
  have sub : c1124bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps113u4.bounds)
  exact c1124tree.paid (domain := p113.wheel) (blocks := c1124bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(5824,930),(5916,943),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6808,1075),(6856,1081),(6904,1089),(6948,1096),(6980,1100),(6996,1103),(7056,1111),(7108,1120),(7168,1129),(7232,1138),(7300,1148),(7360,1159),(7468,1169),(7600,1186),(7728,1207),(7880,1227),(8040,1251),(8208,1277),(8320,1291)]
def c1125tree : CapTree := (.slab .leaf .leaf)
theorem c1125 : PaidIndex 37 1125 := by
  have sub : c1125bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps113u4.bounds)
  exact c1125tree.paid (domain := p113.wheel) (blocks := c1125bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(5592,896),(5684,909),(5784,924),(5888,940),(6008,957),(6128,976),(6272,996),(6424,1019),(6540,1034),(6576,1042),(6584,1044),(6624,1048),(6676,1056),(6740,1064),(6772,1069),(6796,1074),(6872,1083),(6944,1095),(7024,1107),(7104,1119),(7192,1132),(7284,1146),(7392,1161),(7516,1177),(7672,1198),(7856,1223),(7980,1242)]
def c1126tree : CapTree := (.slab .leaf .leaf)
theorem c1126 : PaidIndex 37 1126 := by
  have sub : c1126bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps113u4.bounds)
  exact c1126tree.paid (domain := p113.wheel) (blocks := c1126bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(5356,864),(5400,874),(5448,880),(5532,889),(5640,903),(5756,920),(5880,938),(6020,959),(6172,982),(6280,998),(6328,1005),(6348,1007),(6396,1013),(6452,1023),(6500,1029),(6516,1031),(6580,1043),(6648,1053),(6740,1064),(6844,1079),(6944,1095),(7056,1111),(7168,1129),(7288,1147),(7428,1166),(7620,1189),(7652,1194)]
def c1127tree : CapTree := (.slab .leaf .leaf)
theorem c1127 : PaidIndex 37 1127 := by
  have sub : c1127bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps113u4.bounds)
  exact c1127tree.paid (domain := p113.wheel) (blocks := c1127bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1127 (by decide +kernel)
def c1128bounds : List (ℕ × ℕ) := [(5160,834),(5228,845),(5292,856),(5368,867),(5444,879),(5548,892),(5684,909),(5824,930),(5996,954),(6036,962),(6096,970),(6148,980),(6172,982),(6216,988),(6236,992),(6284,999),(6368,1010),(6452,1023),(6556,1037),(6652,1054),(6772,1069),(6892,1088),(7028,1108),(7168,1129),(7320,1151),(7340,1156)]
def c1128tree : CapTree := (.slab .leaf .leaf)
theorem c1128 : PaidIndex 37 1128 := by
  have sub : c1128bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps113u4.bounds)
  exact c1128tree.paid (domain := p113.wheel) (blocks := c1128bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(4956,803),(5016,815),(5108,825),(5188,840),(5280,853),(5368,867),(5480,882),(5616,901),(5772,923),(5804,926),(5860,936),(5940,945),(5964,949),(5988,952),(6012,958),(6092,969),(6172,982),(6268,995),(6380,1011),(6500,1029),(6624,1048),(6760,1068),(6908,1090),(7040,1110)]
def c1129tree : CapTree := (.slab .leaf .leaf)
theorem c1129 : PaidIndex 37 1129 := by
  have sub : c1129bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps113u4.bounds)
  exact c1129tree.paid (domain := p113.wheel) (blocks := c1129bounds) (fun c h => Caps113u4.sound c (sub h)) 37 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(4928,793),(5040,810),(5180,829),(5324,852),(5496,875),(5716,904),(5745,911),(5762,913),(5880,929),(6006,948),(6152,968),(6316,992),(6482,1018),(6656,1045),(6750,1056)]
def c1130tree : CapTree := (.slab .leaf .leaf)
theorem c1130 : PaidIndex 37 1130 := by
  have sub : c1130bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps113u1.bounds)
  exact c1130tree.paid (domain := p113.wheel) (blocks := c1130bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(4780,772),(4890,786),(4996,804),(5124,821),(5268,843),(5426,866),(5616,889),(5634,892),(5667,897),(5726,906),(5820,923),(5952,939),(6092,960),(6272,983),(6456,1012),(6640,1040),(6656,1045)]
def c1131tree : CapTree := (.slab .leaf .leaf)
theorem c1131 : PaidIndex 37 1131 := by
  have sub : c1131bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps113u1.bounds)
  exact c1131tree.paid (domain := p113.wheel) (blocks := c1131bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(4622,744),(4720,763),(4822,779),(4950,796),(5090,817),(5258,840),(5352,856),(5426,866),(5446,868),(5514,877),(5534,878),(5664,896),(5790,917),(5944,937),(6098,962),(6282,987),(6473,1014)]
def c1132tree : CapTree := (.slab .leaf .leaf)
theorem c1132 : PaidIndex 37 1132 := by
  have sub : c1132bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps113u1.bounds)
  exact c1132tree.paid (domain := p113.wheel) (blocks := c1132bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(4427,717),(4512,733),(4632,747),(4742,767),(4878,785),(5026,808),(5138,825),(5190,832),(5196,834),(5280,844),(5292,847),(5364,857),(5466,871),(5612,888),(5748,911),(5900,933),(6062,958),(6208,976)]
def c1133tree : CapTree := (.slab .leaf .leaf)
theorem c1133 : PaidIndex 37 1133 := by
  have sub : c1133bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps113u1.bounds)
  exact c1133tree.paid (domain := p113.wheel) (blocks := c1133bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1133 (by decide +kernel)
def c1134bounds : List (ℕ × ℕ) := [(4246,690),(4346,705),(4436,720),(4552,737),(4686,756),(4806,777),(4944,794),(4958,798),(5010,806),(5079,816),(5082,816),(5176,828),(5268,843),(5364,857),(5492,874),(5652,895),(5808,921),(5954,940)]
def c1134tree : CapTree := (.slab .leaf .leaf)
theorem c1134 : PaidIndex 37 1134 := by
  have sub : c1134bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps113u1.bounds)
  exact c1134tree.paid (domain := p113.wheel) (blocks := c1134bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5664,896),(5710,903)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 37 1135 := by
  have sub : c1135bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps113u1.bounds)
  exact c1135tree.paid (domain := p113.wheel) (blocks := c1135bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(3878,632),(3912,638),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5136,824),(5282,845),(5450,869),(5476,874)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 37 1136 := by
  have sub : c1136bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps113u1.bounds)
  exact c1136tree.paid (domain := p113.wheel) (blocks := c1136bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(3782,619),(3894,635),(3998,654),(4106,671),(4246,690),(4380,710),(4396,713),(4436,720),(4491,728),(4504,731),(4606,742),(4712,759),(4802,776),(4908,791),(5032,809),(5180,829),(5251,840)]
def c1137tree : CapTree := (.slab .leaf .leaf)
theorem c1137 : PaidIndex 37 1137 := by
  have sub : c1137bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps113u1.bounds)
  exact c1137tree.paid (domain := p113.wheel) (blocks := c1137bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(3630,597),(3714,611),(3812,625),(3932,642),(4044,662),(4176,681),(4202,683),(4276,694),(4310,698),(4356,706),(4430,719),(4508,732),(4622,744),(4720,763),(4838,780),(4960,799),(5036,810)]
def c1138tree : CapTree := (.slab .leaf .leaf)
theorem c1138 : PaidIndex 37 1138 := by
  have sub : c1138bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps113u1.bounds)
  exact c1138tree.paid (domain := p113.wheel) (blocks := c1138bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1138 (by decide +kernel)
def c1139bounds : List (ℕ × ℕ) := [(3458,574),(3526,583),(3618,595),(3710,610),(3820,626),(3960,645),(4020,657),(4066,665),(4082,668),(4116,673),(4137,675),(4176,681),(4246,690),(4340,703),(4427,717),(4512,733),(4632,747),(4742,767),(4830,780)]
def c1139tree : CapTree := (.slab .leaf .leaf)
theorem c1139 : PaidIndex 37 1139 := by
  have sub : c1139bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps113u1.bounds)
  exact c1139tree.paid (domain := p113.wheel) (blocks := c1139bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(3336,554),(3400,565),(3500,576),(3586,593),(3700,608),(3834,627),(3882,633),(3960,645),(3971,649),(4026,658),(4086,669),(4170,679),(4254,692),(4360,707),(4458,725),(4584,741),(4632,747)]
def c1140tree : CapTree := (.slab .leaf .leaf)
theorem c1140 : PaidIndex 37 1140 := by
  have sub : c1140bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps113u1.bounds)
  exact c1140tree.paid (domain := p113.wheel) (blocks := c1140bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(3210,535),(3282,546),(3354,559),(3444,571),(3546,586),(3668,604),(3714,611),(3786,620),(3804,624),(3811,625),(3878,632),(3966,647),(4044,662),(4142,675),(4254,692),(4380,710),(4442,723)]
def c1141tree : CapTree := (.slab .leaf .leaf)
theorem c1141 : PaidIndex 37 1141 := by
  have sub : c1141bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps113u1.bounds)
  exact c1141tree.paid (domain := p113.wheel) (blocks := c1141bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(3092,514),(3156,527),(3222,538),(3312,549),(3400,565),(3516,580),(3552,587),(3612,594),(3638,599),(3658,602),(3668,604),(3736,613),(3812,625),(3908,637),(3995,652),(4082,668),(4200,682),(4260,694)]
def c1142tree : CapTree := (.slab .leaf .leaf)
theorem c1142 : PaidIndex 37 1142 := by
  have sub : c1142bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps113u1.bounds)
  exact c1142tree.paid (domain := p113.wheel) (blocks := c1142bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1142 (by decide +kernel)
def c1143bounds : List (ℕ × ℕ) := [(2924,487),(2946,491),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4085,669)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 37 1143 := by
  have sub : c1143bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps113u1.bounds)
  exact c1143tree.paid (domain := p113.wheel) (blocks := c1143bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(2882,483),(2960,494),(3048,507),(3136,522),(3216,537),(3324,551),(3354,559),(3370,561),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3918,640)]
def c1144tree : CapTree := (.slab .leaf .leaf)
theorem c1144 : PaidIndex 37 1144 := by
  have sub : c1144bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps113u1.bounds)
  exact c1144tree.paid (domain := p113.wheel) (blocks := c1144bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1144 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩,⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩,⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩,⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩,⟨1143, c1143⟩,⟨1144, c1144⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1145bounds : List (ℕ × ℕ) := [(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3810,625)]
def c1145tree : CapTree := .leaf
theorem c1145 : PaidIndex 37 1145 := by
  have sub : c1145bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps113u1.bounds)
  exact c1145tree.paid (domain := p113.wheel) (blocks := c1145bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(2736,461),(2808,472),(2892,484),(2990,499),(3102,515),(3150,524),(3186,533),(3210,535),(3234,539),(3236,539),(3288,547),(3347,556),(3410,566),(3504,577),(3586,593),(3680,606),(3758,617)]
def c1146tree : CapTree := (.slab .leaf .leaf)
theorem c1146 : PaidIndex 37 1146 := by
  have sub : c1146bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps113u1.bounds)
  exact c1146tree.paid (domain := p113.wheel) (blocks := c1146bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(2586,437),(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3546,586),(3604,594)]
def c1147tree : CapTree := .leaf
theorem c1147 : PaidIndex 37 1147 := by
  have sub : c1147bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps113u1.bounds)
  exact c1147tree.paid (domain := p113.wheel) (blocks := c1147bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(2484,422),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3456,573)]
def c1148tree : CapTree := .leaf
theorem c1148 : PaidIndex 37 1148 := by
  have sub : c1148bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps113u1.bounds)
  exact c1148tree.paid (domain := p113.wheel) (blocks := c1148bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(2386,405),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3314,550)]
def c1149tree : CapTree := .leaf
theorem c1149 : PaidIndex 37 1149 := by
  have sub : c1149bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps113u1.bounds)
  exact c1149tree.paid (domain := p113.wheel) (blocks := c1149bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(2296,390),(2322,394),(2342,398),(2370,402),(2390,406),(2436,410),(2476,418),(2496,425),(2526,428),(2556,433),(2590,438),(2618,444),(2646,449),(2686,454),(2736,461),(2792,469),(2846,479),(2928,488),(3002,502),(3102,515),(3178,531)]
def c1150tree : CapTree := .leaf
theorem c1150 : PaidIndex 37 1150 := by
  have sub : c1150bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps113u1.bounds)
  exact c1150tree.paid (domain := p113.wheel) (blocks := c1150bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(2252,384),(2326,395),(2410,408),(2490,423),(2568,435),(2586,437),(2604,442),(2634,446),(2644,448),(2690,455),(2746,463),(2816,473),(2906,485),(2994,500),(3048,507)]
def c1151tree : CapTree := (.slab .leaf .leaf)
theorem c1151 : PaidIndex 37 1151 := by
  have sub : c1151bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps113u1.bounds)
  exact c1151tree.paid (domain := p113.wheel) (blocks := c1151bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1151 (by decide +kernel)
def c1152bounds : List (ℕ × ℕ) := [(2202,379),(2260,386),(2336,397),(2436,410),(2526,428),(2528,429),(2568,435),(2604,442),(2644,448),(2690,455),(2746,463),(2816,473),(2906,485),(2923,487)]
def c1152tree : CapTree := (.slab .leaf .leaf)
theorem c1152 : PaidIndex 37 1152 := by
  have sub : c1152bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps113u1.bounds)
  exact c1152tree.paid (domain := p113.wheel) (blocks := c1152bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1152 (by decide +kernel)
def c1153bounds : List (ℕ × ℕ) := [(2154,370),(2202,379),(2284,388),(2370,402),(2476,418),(2480,419),(2494,425),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2846,479),(2883,484)]
def c1153tree : CapTree := (.slab .leaf .leaf)
theorem c1153 : PaidIndex 37 1153 := by
  have sub : c1153bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1153bounds.Sublist Caps113u1.bounds)
  exact c1153tree.paid (domain := p113.wheel) (blocks := c1153bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1153 (by decide +kernel)
def c1154bounds : List (ℕ × ℕ) := [(2064,358),(2126,366),(2194,377),(2288,389),(2386,405),(2390,406),(2427,409),(2456,415),(2506,427),(2582,436),(2646,449),(2736,461),(2804,472)]
def c1154tree : CapTree := (.slab .leaf .leaf)
theorem c1154 : PaidIndex 37 1154 := by
  have sub : c1154bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1154bounds.Sublist Caps113u1.bounds)
  exact c1154tree.paid (domain := p113.wheel) (blocks := c1154bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1154 (by decide +kernel)
def c1155bounds : List (ℕ × ℕ) := [(1982,344),(2020,352),(2072,359),(2136,368),(2220,380),(2296,390),(2326,395),(2329,396),(2360,400),(2440,411),(2496,425),(2568,435),(2644,448),(2689,455)]
def c1155tree : CapTree := (.slab .leaf .leaf)
theorem c1155 : PaidIndex 37 1155 := by
  have sub : c1155bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1155bounds.Sublist Caps113u1.bounds)
  exact c1155tree.paid (domain := p113.wheel) (blocks := c1155bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1155 (by decide +kernel)
def c1156bounds : List (ℕ × ℕ) := [(1898,332),(1956,339),(2004,349),(2064,358),(2148,369),(2190,376),(2236,382),(2252,384),(2322,394),(2406,407),(2483,420),(2568,435),(2579,436)]
def c1156tree : CapTree := (.slab .leaf .leaf)
theorem c1156 : PaidIndex 37 1156 := by
  have sub : c1156bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1156bounds.Sublist Caps113u1.bounds)
  exact c1156tree.paid (domain := p113.wheel) (blocks := c1156bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1156 (by decide +kernel)
def c1157bounds : List (ℕ × ℕ) := [(1824,319),(1872,326),(1922,334),(1970,343),(2020,352),(2086,361),(2120,365),(2146,369),(2160,371),(2198,378),(2256,385),(2326,395),(2406,407),(2473,418)]
def c1157tree : CapTree := (.slab .leaf .leaf)
theorem c1157 : PaidIndex 37 1157 := by
  have sub : c1157bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1157bounds.Sublist Caps113u1.bounds)
  exact c1157tree.paid (domain := p113.wheel) (blocks := c1157bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1157 (by decide +kernel)
def c1158bounds : List (ℕ × ℕ) := [(1760,307),(1806,315),(1850,323),(1896,331),(1956,339),(1994,347),(2010,350),(2024,353),(2036,355),(2059,357),(2060,357),(2100,362),(2148,369),(2194,377),(2256,385),(2330,396),(2372,403)]
def c1158tree : CapTree := (.slab .leaf .leaf)
theorem c1158 : PaidIndex 37 1158 := by
  have sub : c1158bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1158bounds.Sublist Caps113u1.bounds)
  exact c1158tree.paid (domain := p113.wheel) (blocks := c1158bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1158 (by decide +kernel)
def c1159bounds : List (ℕ × ℕ) := [(1692,296),(1734,303),(1776,311),(1820,318),(1872,326),(1922,334),(1936,336),(1944,338),(1966,342),(1977,344),(1992,346),(2010,350),(2034,354),(2064,358),(2102,363),(2154,370),(2202,379),(2274,387)]
def c1159tree : CapTree := (.slab .leaf .leaf)
theorem c1159 : PaidIndex 37 1159 := by
  have sub : c1159bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1159bounds.Sublist Caps113u1.bounds)
  exact c1159tree.paid (domain := p113.wheel) (blocks := c1159bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1159 (by decide +kernel)
def c1160bounds : List (ℕ × ℕ) := [(1622,286),(1672,292),(1726,301),(1776,311),(1828,320),(1832,322),(1854,324),(1882,328),(1890,329),(1897,332),(1902,333),(1936,336),(1966,342),(2000,348),(2034,354),(2076,360),(2132,367),(2181,375)]
def c1160tree : CapTree := (.slab .leaf .leaf)
theorem c1160 : PaidIndex 37 1160 := by
  have sub : c1160bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1160bounds.Sublist Caps113u1.bounds)
  exact c1160tree.paid (domain := p113.wheel) (blocks := c1160bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1160 (by decide +kernel)
def c1161bounds : List (ℕ × ℕ) := [(1552,275),(1580,280),(1610,285),(1662,291),(1722,300),(1772,310),(1776,311),(1802,314),(1821,319),(1824,319),(1850,323),(1882,328),(1902,333),(1940,337),(1982,344),(2016,351),(2060,357),(2092,362)]
def c1161tree : CapTree := (.slab .leaf .leaf)
theorem c1161 : PaidIndex 37 1161 := by
  have sub : c1161bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1161bounds.Sublist Caps113u1.bounds)
  exact c1161tree.paid (domain := p113.wheel) (blocks := c1161bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1161 (by decide +kernel)
def c1162bounds : List (ℕ × ℕ) := [(1496,261),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2006,350)]
def c1162tree : CapTree := .leaf
theorem c1162 : PaidIndex 37 1162 := by
  have sub : c1162bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1162bounds.Sublist Caps113u1.bounds)
  exact c1162tree.paid (domain := p113.wheel) (blocks := c1162bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1162 (by decide +kernel)
def c1163bounds : List (ℕ × ℕ) := [(1442,251),(1482,258),(1526,265),(1542,273),(1562,276),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1924,335)]
def c1163tree : CapTree := .leaf
theorem c1163 : PaidIndex 37 1163 := by
  have sub : c1163bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1163bounds.Sublist Caps113u1.bounds)
  exact c1163tree.paid (domain := p113.wheel) (blocks := c1163bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1163 (by decide +kernel)
def c1164bounds : List (ℕ × ℕ) := [(1376,241),(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1845,323)]
def c1164tree : CapTree := .leaf
theorem c1164 : PaidIndex 37 1164 := by
  have sub : c1164bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1164bounds.Sublist Caps113u1.bounds)
  exact c1164tree.paid (domain := p113.wheel) (blocks := c1164bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1164 (by decide +kernel)
def c1165bounds : List (ℕ × ℕ) := [(1332,232),(1364,239),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309)]
def c1165tree : CapTree := .leaf
theorem c1165 : PaidIndex 37 1165 := by
  have sub : c1165bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1165bounds.Sublist Caps113u1.bounds)
  exact c1165tree.paid (domain := p113.wheel) (blocks := c1165bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1165 (by decide +kernel)
def c1166bounds : List (ℕ × ℕ) := [(1286,226),(1320,230),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1697,298)]
def c1166tree : CapTree := .leaf
theorem c1166 : PaidIndex 37 1166 := by
  have sub : c1166bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1166bounds.Sublist Caps113u1.bounds)
  exact c1166tree.paid (domain := p113.wheel) (blocks := c1166bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1166 (by decide +kernel)
def c1167bounds : List (ℕ × ℕ) := [(1268,223),(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1562,276),(1580,280),(1606,284),(1636,288),(1650,289)]
def c1167tree : CapTree := .leaf
theorem c1167 : PaidIndex 37 1167 := by
  have sub : c1167bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1167bounds.Sublist Caps113u1.bounds)
  exact c1167tree.paid (domain := p113.wheel) (blocks := c1167bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1167 (by decide +kernel)
def c1168bounds : List (ℕ × ℕ) := [(1220,215),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1628,287)]
def c1168tree : CapTree := .leaf
theorem c1168 : PaidIndex 37 1168 := by
  have sub : c1168bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1168bounds.Sublist Caps113u1.bounds)
  exact c1168tree.paid (domain := p113.wheel) (blocks := c1168bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1168 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩,⟨1152, c1152⟩,⟨1153, c1153⟩,⟨1154, c1154⟩,⟨1155, c1155⟩,⟨1156, c1156⟩,⟨1157, c1157⟩,⟨1158, c1158⟩,⟨1159, c1159⟩,⟨1160, c1160⟩,⟨1161, c1161⟩,⟨1162, c1162⟩,⟨1163, c1163⟩,⟨1164, c1164⟩,⟨1165, c1165⟩,⟨1166, c1166⟩,⟨1167, c1167⟩,⟨1168, c1168⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1169bounds : List (ℕ × ℕ) := [(1180,207),(1202,212),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1561,276)]
def c1169tree : CapTree := .leaf
theorem c1169 : PaidIndex 37 1169 := by
  have sub : c1169bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1169bounds.Sublist Caps113u1.bounds)
  exact c1169tree.paid (domain := p113.wheel) (blocks := c1169bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1169 (by decide +kernel)
def c1170bounds : List (ℕ × ℕ) := [(1124,199),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1497,262)]
def c1170tree : CapTree := .leaf
theorem c1170 : PaidIndex 37 1170 := by
  have sub : c1170bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1170bounds.Sublist Caps113u1.bounds)
  exact c1170tree.paid (domain := p113.wheel) (blocks := c1170bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1170 (by decide +kernel)
def c1171bounds : List (ℕ × ℕ) := [(1080,191),(1106,195),(1130,200),(1152,204),(1186,208),(1218,214),(1254,220),(1302,227),(1346,235),(1392,243),(1436,250)]
def c1171tree : CapTree := .leaf
theorem c1171 : PaidIndex 37 1171 := by
  have sub : c1171bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1171bounds.Sublist Caps113u1.bounds)
  exact c1171tree.paid (domain := p113.wheel) (blocks := c1171bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1171 (by decide +kernel)
def c1172bounds : List (ℕ × ℕ) := [(1036,185),(1056,188),(1084,192),(1116,197),(1136,202),(1172,206),(1212,213),(1254,220),(1304,228),(1362,237),(1377,242)]
def c1172tree : CapTree := .leaf
theorem c1172 : PaidIndex 37 1172 := by
  have sub : c1172bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1172bounds.Sublist Caps113u1.bounds)
  exact c1172tree.paid (domain := p113.wheel) (blocks := c1172bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1172 (by decide +kernel)
def c1173bounds : List (ℕ × ℕ) := [(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230)]
def c1173tree : CapTree := .leaf
theorem c1173 : PaidIndex 37 1173 := by
  have sub : c1173bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1173bounds.Sublist Caps113u1.bounds)
  exact c1173tree.paid (domain := p113.wheel) (blocks := c1173bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1173 (by decide +kernel)
def c1174bounds : List (ℕ × ℕ) := [(980,175),(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1266,222)]
def c1174tree : CapTree := .leaf
theorem c1174 : PaidIndex 37 1174 := by
  have sub : c1174bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1174bounds.Sublist Caps113u1.bounds)
  exact c1174tree.paid (domain := p113.wheel) (blocks := c1174bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1174 (by decide +kernel)
def c1175bounds : List (ℕ × ℕ) := [(960,171),(980,175),(998,178),(1020,182),(1046,186),(1070,190),(1106,195),(1134,201),(1180,207),(1220,215),(1249,220)]
def c1175tree : CapTree := .leaf
theorem c1175 : PaidIndex 37 1175 := by
  have sub : c1175bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1175bounds.Sublist Caps113u1.bounds)
  exact c1175tree.paid (domain := p113.wheel) (blocks := c1175bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1175 (by decide +kernel)
def c1176bounds : List (ℕ × ℕ) := [(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1214,214)]
def c1176tree : CapTree := .leaf
theorem c1176 : PaidIndex 37 1176 := by
  have sub : c1176bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1176bounds.Sublist Caps113u1.bounds)
  exact c1176tree.paid (domain := p113.wheel) (blocks := c1176bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1176 (by decide +kernel)
def c1177bounds : List (ℕ × ℕ) := [(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1165,206)]
def c1177tree : CapTree := .leaf
theorem c1177 : PaidIndex 37 1177 := by
  have sub : c1177bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1177bounds.Sublist Caps113u1.bounds)
  exact c1177tree.paid (domain := p113.wheel) (blocks := c1177bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1177 (by decide +kernel)
def c1178bounds : List (ℕ × ℕ) := [(842,153),(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1117,198)]
def c1178tree : CapTree := .leaf
theorem c1178 : PaidIndex 37 1178 := by
  have sub : c1178bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1178bounds.Sublist Caps113u1.bounds)
  exact c1178tree.paid (domain := p113.wheel) (blocks := c1178bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1178 (by decide +kernel)
def c1179bounds : List (ℕ × ℕ) := [(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1071,191)]
def c1179tree : CapTree := .leaf
theorem c1179 : PaidIndex 37 1179 := by
  have sub : c1179bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1179bounds.Sublist Caps113u1.bounds)
  exact c1179tree.paid (domain := p113.wheel) (blocks := c1179bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1179 (by decide +kernel)
def c1180bounds : List (ℕ × ℕ) := [(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1027,185)]
def c1180tree : CapTree := .leaf
theorem c1180 : PaidIndex 37 1180 := by
  have sub : c1180bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1180bounds.Sublist Caps113u1.bounds)
  exact c1180tree.paid (domain := p113.wheel) (blocks := c1180bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1180 (by decide +kernel)
def c1181bounds : List (ℕ × ℕ) := [(750,137),(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(985,176)]
def c1181tree : CapTree := .leaf
theorem c1181 : PaidIndex 37 1181 := by
  have sub : c1181bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1181bounds.Sublist Caps113u1.bounds)
  exact c1181tree.paid (domain := p113.wheel) (blocks := c1181bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1181 (by decide +kernel)
def c1182bounds : List (ℕ × ℕ) := [(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(945,170)]
def c1182tree : CapTree := .leaf
theorem c1182 : PaidIndex 37 1182 := by
  have sub : c1182bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1182bounds.Sublist Caps113u1.bounds)
  exact c1182tree.paid (domain := p113.wheel) (blocks := c1182bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1182 (by decide +kernel)
def c1183bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(906,164)]
def c1183tree : CapTree := .leaf
theorem c1183 : PaidIndex 37 1183 := by
  have sub : c1183bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1183bounds.Sublist Caps113u1.bounds)
  exact c1183tree.paid (domain := p113.wheel) (blocks := c1183bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1183 (by decide +kernel)
def c1184bounds : List (ℕ × ℕ) := [(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(869,158)]
def c1184tree : CapTree := .leaf
theorem c1184 : PaidIndex 37 1184 := by
  have sub : c1184bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1184bounds.Sublist Caps113u1.bounds)
  exact c1184tree.paid (domain := p113.wheel) (blocks := c1184bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1184 (by decide +kernel)
def c1185bounds : List (ℕ × ℕ) := [(634,117),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(833,152)]
def c1185tree : CapTree := .leaf
theorem c1185 : PaidIndex 37 1185 := by
  have sub : c1185bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1185bounds.Sublist Caps113u1.bounds)
  exact c1185tree.paid (domain := p113.wheel) (blocks := c1185bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1185 (by decide +kernel)
def c1186bounds : List (ℕ × ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(799,145)]
def c1186tree : CapTree := .leaf
theorem c1186 : PaidIndex 37 1186 := by
  have sub : c1186bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1186bounds.Sublist Caps113u1.bounds)
  exact c1186tree.paid (domain := p113.wheel) (blocks := c1186bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1186 (by decide +kernel)
def c1187bounds : List (ℕ × ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(767,140)]
def c1187tree : CapTree := .leaf
theorem c1187 : PaidIndex 37 1187 := by
  have sub : c1187bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1187bounds.Sublist Caps113u1.bounds)
  exact c1187tree.paid (domain := p113.wheel) (blocks := c1187bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1187 (by decide +kernel)
def c1188bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(735,135)]
def c1188tree : CapTree := .leaf
theorem c1188 : PaidIndex 37 1188 := by
  have sub : c1188bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1188bounds.Sublist Caps113u1.bounds)
  exact c1188tree.paid (domain := p113.wheel) (blocks := c1188bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1188 (by decide +kernel)
def c1189bounds : List (ℕ × ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(715,132)]
def c1189tree : CapTree := .leaf
theorem c1189 : PaidIndex 37 1189 := by
  have sub : c1189bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1189bounds.Sublist Caps113u1.bounds)
  exact c1189tree.paid (domain := p113.wheel) (blocks := c1189bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1189 (by decide +kernel)
def c1190bounds : List (ℕ × ℕ) := [(546,102),(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(705,130)]
def c1190tree : CapTree := .leaf
theorem c1190 : PaidIndex 37 1190 := by
  have sub : c1190bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1190bounds.Sublist Caps113u1.bounds)
  exact c1190tree.paid (domain := p113.wheel) (blocks := c1190bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1190 (by decide +kernel)
def c1191bounds : List (ℕ × ℕ) := [(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(676,125)]
def c1191tree : CapTree := .leaf
theorem c1191 : PaidIndex 37 1191 := by
  have sub : c1191bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1191bounds.Sublist Caps113u1.bounds)
  exact c1191tree.paid (domain := p113.wheel) (blocks := c1191bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1191 (by decide +kernel)
def c1192bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(649,120)]
def c1192tree : CapTree := .leaf
theorem c1192 : PaidIndex 37 1192 := by
  have sub : c1192bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1192bounds.Sublist Caps113u1.bounds)
  exact c1192tree.paid (domain := p113.wheel) (blocks := c1192bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1192 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1169, c1169⟩,⟨1170, c1170⟩,⟨1171, c1171⟩,⟨1172, c1172⟩,⟨1173, c1173⟩,⟨1174, c1174⟩,⟨1175, c1175⟩,⟨1176, c1176⟩,⟨1177, c1177⟩,⟨1178, c1178⟩,⟨1179, c1179⟩,⟨1180, c1180⟩,⟨1181, c1181⟩,⟨1182, c1182⟩,⟨1183, c1183⟩,⟨1184, c1184⟩,⟨1185, c1185⟩,⟨1186, c1186⟩,⟨1187, c1187⟩,⟨1188, c1188⟩,⟨1189, c1189⟩,⟨1190, c1190⟩,⟨1191, c1191⟩,⟨1192, c1192⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1193bounds : List (ℕ × ℕ) := [(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(622,116)]
def c1193tree : CapTree := .leaf
theorem c1193 : PaidIndex 37 1193 := by
  have sub : c1193bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1193bounds.Sublist Caps113u1.bounds)
  exact c1193tree.paid (domain := p113.wheel) (blocks := c1193bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1193 (by decide +kernel)
def c1194bounds : List (ℕ × ℕ) := [(462,88),(470,89),(476,90),(482,92),(492,93),(506,95),(516,97),(524,99),(540,101),(554,104),(566,107),(586,109),(597,112)]
def c1194tree : CapTree := .leaf
theorem c1194 : PaidIndex 37 1194 := by
  have sub : c1194bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1194bounds.Sublist Caps113u1.bounds)
  exact c1194tree.paid (domain := p113.wheel) (blocks := c1194bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1194 (by decide +kernel)
def c1195bounds : List (ℕ × ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(572,108)]
def c1195tree : CapTree := .leaf
theorem c1195 : PaidIndex 37 1195 := by
  have sub : c1195bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1195bounds.Sublist Caps113u1.bounds)
  exact c1195tree.paid (domain := p113.wheel) (blocks := c1195bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1195 (by decide +kernel)
def c1196bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(549,103)]
def c1196tree : CapTree := .leaf
theorem c1196 : PaidIndex 37 1196 := by
  have sub : c1196bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1196bounds.Sublist Caps113u1.bounds)
  exact c1196tree.paid (domain := p113.wheel) (blocks := c1196bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1196 (by decide +kernel)
def c1197bounds : List (ℕ × ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(541,102)]
def c1197tree : CapTree := .leaf
theorem c1197 : PaidIndex 37 1197 := by
  have sub : c1197bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1197bounds.Sublist Caps113u1.bounds)
  exact c1197tree.paid (domain := p113.wheel) (blocks := c1197bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1197 (by decide +kernel)
def c1198bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(526,100)]
def c1198tree : CapTree := .leaf
theorem c1198 : PaidIndex 37 1198 := by
  have sub : c1198bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1198bounds.Sublist Caps113u1.bounds)
  exact c1198tree.paid (domain := p113.wheel) (blocks := c1198bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1198 (by decide +kernel)
def c1199bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(505,95)]
def c1199tree : CapTree := .leaf
theorem c1199 : PaidIndex 37 1199 := by
  have sub : c1199bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1199bounds.Sublist Caps113u1.bounds)
  exact c1199tree.paid (domain := p113.wheel) (blocks := c1199bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1199 (by decide +kernel)
def c1200bounds : List (ℕ × ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(484,93)]
def c1200tree : CapTree := .leaf
theorem c1200 : PaidIndex 37 1200 := by
  have sub : c1200bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1200bounds.Sublist Caps113u1.bounds)
  exact c1200tree.paid (domain := p113.wheel) (blocks := c1200bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1200 (by decide +kernel)
def c1201bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(464,89)]
def c1201tree : CapTree := .leaf
theorem c1201 : PaidIndex 37 1201 := by
  have sub : c1201bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1201bounds.Sublist Caps113u1.bounds)
  exact c1201tree.paid (domain := p113.wheel) (blocks := c1201bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1201 (by decide +kernel)
def c1202bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(445,85)]
def c1202tree : CapTree := .leaf
theorem c1202 : PaidIndex 37 1202 := by
  have sub : c1202bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1202bounds.Sublist Caps113u1.bounds)
  exact c1202tree.paid (domain := p113.wheel) (blocks := c1202bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1202 (by decide +kernel)
def c1203bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(422,80),(427,82)]
def c1203tree : CapTree := .leaf
theorem c1203 : PaidIndex 37 1203 := by
  have sub : c1203bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1203bounds.Sublist Caps113u1.bounds)
  exact c1203tree.paid (domain := p113.wheel) (blocks := c1203bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1203 (by decide +kernel)
def c1204bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(409,78)]
def c1204tree : CapTree := .leaf
theorem c1204 : PaidIndex 37 1204 := by
  have sub : c1204bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1204bounds.Sublist Caps113u1.bounds)
  exact c1204tree.paid (domain := p113.wheel) (blocks := c1204bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1204 (by decide +kernel)
def c1205bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(393,76)]
def c1205tree : CapTree := .leaf
theorem c1205 : PaidIndex 37 1205 := by
  have sub : c1205bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1205bounds.Sublist Caps113u1.bounds)
  exact c1205tree.paid (domain := p113.wheel) (blocks := c1205bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1205 (by decide +kernel)
def c1206bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(377,72)]
def c1206tree : CapTree := .leaf
theorem c1206 : PaidIndex 37 1206 := by
  have sub : c1206bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1206bounds.Sublist Caps113u1.bounds)
  exact c1206tree.paid (domain := p113.wheel) (blocks := c1206bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1206 (by decide +kernel)
def c1207bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60),(310,61),(318,62),(330,64),(346,66),(361,69)]
def c1207tree : CapTree := .leaf
theorem c1207 : PaidIndex 37 1207 := by
  have sub : c1207bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1207bounds.Sublist Caps113u1.bounds)
  exact c1207tree.paid (domain := p113.wheel) (blocks := c1207bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1207 (by decide +kernel)
def c1208bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66)]
def c1208tree : CapTree := .leaf
theorem c1208 : PaidIndex 37 1208 := by
  have sub : c1208bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1208bounds.Sublist Caps113u1.bounds)
  exact c1208tree.paid (domain := p113.wheel) (blocks := c1208bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1208 (by decide +kernel)
def c1209bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(332,65)]
def c1209tree : CapTree := .leaf
theorem c1209 : PaidIndex 37 1209 := by
  have sub : c1209bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1209bounds.Sublist Caps113u1.bounds)
  exact c1209tree.paid (domain := p113.wheel) (blocks := c1209bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1209 (by decide +kernel)
def c1210bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(319,63)]
def c1210tree : CapTree := .leaf
theorem c1210 : PaidIndex 37 1210 := by
  have sub : c1210bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1210bounds.Sublist Caps113u1.bounds)
  exact c1210tree.paid (domain := p113.wheel) (blocks := c1210bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1210 (by decide +kernel)
def c1211bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61)]
def c1211tree : CapTree := .leaf
theorem c1211 : PaidIndex 37 1211 := by
  have sub : c1211bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1211bounds.Sublist Caps113u1.bounds)
  exact c1211tree.paid (domain := p113.wheel) (blocks := c1211bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1211 (by decide +kernel)
def c1212bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(306,61)]
def c1212tree : CapTree := .leaf
theorem c1212 : PaidIndex 37 1212 := by
  have sub : c1212bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1212bounds.Sublist Caps113u1.bounds)
  exact c1212tree.paid (domain := p113.wheel) (blocks := c1212bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1212 (by decide +kernel)
def c1213bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(293,58)]
def c1213tree : CapTree := .leaf
theorem c1213 : PaidIndex 37 1213 := by
  have sub : c1213bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1213bounds.Sublist Caps113u1.bounds)
  exact c1213tree.paid (domain := p113.wheel) (blocks := c1213bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1213 (by decide +kernel)
def c1214bounds : List (ℕ × ℕ) := [(230,47),(240,48),(252,51),(266,53),(278,56),(281,57)]
def c1214tree : CapTree := .leaf
theorem c1214 : PaidIndex 37 1214 := by
  have sub : c1214bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1214bounds.Sublist Caps113u1.bounds)
  exact c1214tree.paid (domain := p113.wheel) (blocks := c1214bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1214 (by decide +kernel)
def c1215bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(270,54)]
def c1215tree : CapTree := .leaf
theorem c1215 : PaidIndex 37 1215 := by
  have sub : c1215bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1215bounds.Sublist Caps113u1.bounds)
  exact c1215tree.paid (domain := p113.wheel) (blocks := c1215bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1215 (by decide +kernel)
def c1216bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(259,52)]
def c1216tree : CapTree := .leaf
theorem c1216 : PaidIndex 37 1216 := by
  have sub : c1216bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1216bounds.Sublist Caps113u1.bounds)
  exact c1216tree.paid (domain := p113.wheel) (blocks := c1216bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1216 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1193, c1193⟩,⟨1194, c1194⟩,⟨1195, c1195⟩,⟨1196, c1196⟩,⟨1197, c1197⟩,⟨1198, c1198⟩,⟨1199, c1199⟩,⟨1200, c1200⟩,⟨1201, c1201⟩,⟨1202, c1202⟩,⟨1203, c1203⟩,⟨1204, c1204⟩,⟨1205, c1205⟩,⟨1206, c1206⟩,⟨1207, c1207⟩,⟨1208, c1208⟩,⟨1209, c1209⟩,⟨1210, c1210⟩,⟨1211, c1211⟩,⟨1212, c1212⟩,⟨1213, c1213⟩,⟨1214, c1214⟩,⟨1215, c1215⟩,⟨1216, c1216⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow37Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1217bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(248,51)]
def c1217tree : CapTree := .leaf
theorem c1217 : PaidIndex 37 1217 := by
  have sub : c1217bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1217bounds.Sublist Caps113u1.bounds)
  exact c1217tree.paid (domain := p113.wheel) (blocks := c1217bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1217 (by decide +kernel)
def c1218bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(238,48)]
def c1218tree : CapTree := .leaf
theorem c1218 : PaidIndex 37 1218 := by
  have sub : c1218bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1218bounds.Sublist Caps113u1.bounds)
  exact c1218tree.paid (domain := p113.wheel) (blocks := c1218bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1218 (by decide +kernel)
def c1219bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(235,48)]
def c1219tree : CapTree := .leaf
theorem c1219 : PaidIndex 37 1219 := by
  have sub : c1219bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1219bounds.Sublist Caps113u1.bounds)
  exact c1219tree.paid (domain := p113.wheel) (blocks := c1219bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1219 (by decide +kernel)
def c1220bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(228,47)]
def c1220tree : CapTree := .leaf
theorem c1220 : PaidIndex 37 1220 := by
  have sub : c1220bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1220bounds.Sublist Caps113u1.bounds)
  exact c1220tree.paid (domain := p113.wheel) (blocks := c1220bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1220 (by decide +kernel)
def c1221bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(219,47)]
def c1221tree : CapTree := .leaf
theorem c1221 : PaidIndex 37 1221 := by
  have sub : c1221bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1221bounds.Sublist Caps113u1.bounds)
  exact c1221tree.paid (domain := p113.wheel) (blocks := c1221bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1221 (by decide +kernel)
def c1222bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43)]
def c1222tree : CapTree := .leaf
theorem c1222 : PaidIndex 37 1222 := by
  have sub : c1222bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1222bounds.Sublist Caps113u1.bounds)
  exact c1222tree.paid (domain := p113.wheel) (blocks := c1222bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1222 (by decide +kernel)
def c1223bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(201,43)]
def c1223tree : CapTree := .leaf
theorem c1223 : PaidIndex 37 1223 := by
  have sub : c1223bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1223bounds.Sublist Caps113u1.bounds)
  exact c1223tree.paid (domain := p113.wheel) (blocks := c1223bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1223 (by decide +kernel)
def c1224bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(193,41)]
def c1224tree : CapTree := .leaf
theorem c1224 : PaidIndex 37 1224 := by
  have sub : c1224bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1224bounds.Sublist Caps113u1.bounds)
  exact c1224tree.paid (domain := p113.wheel) (blocks := c1224bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1224 (by decide +kernel)
def c1225bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(185,39)]
def c1225tree : CapTree := .leaf
theorem c1225 : PaidIndex 37 1225 := by
  have sub : c1225bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1225bounds.Sublist Caps113u1.bounds)
  exact c1225tree.paid (domain := p113.wheel) (blocks := c1225bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1225 (by decide +kernel)
def c1226bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(178,38)]
def c1226tree : CapTree := .leaf
theorem c1226 : PaidIndex 37 1226 := by
  have sub : c1226bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1226bounds.Sublist Caps113u1.bounds)
  exact c1226tree.paid (domain := p113.wheel) (blocks := c1226bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1226 (by decide +kernel)
def c1227bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(170,37)]
def c1227tree : CapTree := .leaf
theorem c1227 : PaidIndex 37 1227 := by
  have sub : c1227bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1227bounds.Sublist Caps113u1.bounds)
  exact c1227tree.paid (domain := p113.wheel) (blocks := c1227bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1227 (by decide +kernel)
def c1228bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(163,36)]
def c1228tree : CapTree := .leaf
theorem c1228 : PaidIndex 37 1228 := by
  have sub : c1228bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1228bounds.Sublist Caps113u1.bounds)
  exact c1228tree.paid (domain := p113.wheel) (blocks := c1228bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1228 (by decide +kernel)
def c1229bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(157,34)]
def c1229tree : CapTree := .leaf
theorem c1229 : PaidIndex 37 1229 := by
  have sub : c1229bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1229bounds.Sublist Caps113u1.bounds)
  exact c1229tree.paid (domain := p113.wheel) (blocks := c1229bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1229 (by decide +kernel)
def c1230bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(150,32)]
def c1230tree : CapTree := .leaf
theorem c1230 : PaidIndex 37 1230 := by
  have sub : c1230bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1230bounds.Sublist Caps113u1.bounds)
  exact c1230tree.paid (domain := p113.wheel) (blocks := c1230bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1230 (by decide +kernel)
def c1231bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(144,31)]
def c1231tree : CapTree := .leaf
theorem c1231 : PaidIndex 37 1231 := by
  have sub : c1231bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1231bounds.Sublist Caps113u1.bounds)
  exact c1231tree.paid (domain := p113.wheel) (blocks := c1231bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1231 (by decide +kernel)
def c1232bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(138,30)]
def c1232tree : CapTree := .leaf
theorem c1232 : PaidIndex 37 1232 := by
  have sub : c1232bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1232bounds.Sublist Caps113u1.bounds)
  exact c1232tree.paid (domain := p113.wheel) (blocks := c1232bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1232 (by decide +kernel)
def c1233bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(134,29)]
def c1233tree : CapTree := .leaf
theorem c1233 : PaidIndex 37 1233 := by
  have sub : c1233bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1233bounds.Sublist Caps113u1.bounds)
  exact c1233tree.paid (domain := p113.wheel) (blocks := c1233bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1233 (by decide +kernel)
def c1234bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(133,29)]
def c1234tree : CapTree := .leaf
theorem c1234 : PaidIndex 37 1234 := by
  have sub : c1234bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1234bounds.Sublist Caps113u1.bounds)
  exact c1234tree.paid (domain := p113.wheel) (blocks := c1234bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1234 (by decide +kernel)
def c1239bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(108,24)]
def c1239tree : CapTree := .leaf
theorem c1239 : PaidIndex 37 1239 := by
  have sub : c1239bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1239bounds.Sublist Caps113u1.bounds)
  exact c1239tree.paid (domain := p113.wheel) (blocks := c1239bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1239 (by decide +kernel)
def c1240bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(103,24)]
def c1240tree : CapTree := .leaf
theorem c1240 : PaidIndex 37 1240 := by
  have sub : c1240bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1240bounds.Sublist Caps113u1.bounds)
  exact c1240tree.paid (domain := p113.wheel) (blocks := c1240bounds) (fun c h => Caps113u1.sound c (sub h)) 37 1240 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 37 j } := [⟨1217, c1217⟩,⟨1218, c1218⟩,⟨1219, c1219⟩,⟨1220, c1220⟩,⟨1221, c1221⟩,⟨1222, c1222⟩,⟨1223, c1223⟩,⟨1224, c1224⟩,⟨1225, c1225⟩,⟨1226, c1226⟩,⟨1227, c1227⟩,⟨1228, c1228⟩,⟨1229, c1229⟩,⟨1230, c1230⟩,⟨1231, c1231⟩,⟨1232, c1232⟩,⟨1233, c1233⟩,⟨1234, c1234⟩,⟨1239, c1239⟩,⟨1240, c1240⟩]
def batch : PaidBatch 37 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 20 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow37Part06

namespace LegendreP2.Proofs.H25.Wheel37
def batch : PaidBatch 37 := LayerRow37.batch |>.merge WheelTables.WheelRow37Part00.batch |>.merge WheelTables.WheelRow37Part01.batch |>.merge WheelTables.WheelRow37Part02.batch |>.merge WheelTables.WheelRow37Part03.batch |>.merge WheelTables.WheelRow37Part04.batch |>.merge WheelTables.WheelRow37Part05.batch |>.merge WheelTables.WheelRow37Part06.batch
def slots : List ℕ := [1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1239, 1240, 1304, 1305, 1306, 1307, 1308, 1313, 1314]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 37 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 171 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel37
