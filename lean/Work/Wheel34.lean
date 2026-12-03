import CapsGroup127
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1006bounds : List (ℕ × ℕ) := [(47460,6614),(48030,6683),(48600,6765),(49170,6844),(49830,6922),(50595,7017),(51510,7124),(52545,7254),(53595,7401),(54690,7549),(55935,7702),(56790,7795),(57210,7861),(57420,7876),(57765,7920),(58350,7995),(58455,8013),(58965,8078),(59610,8164),(60345,8254),(61155,8355),(62070,8466),(63090,8592),(64125,8734),(65355,8879),(66630,9049),(68085,9225),(69690,9426),(70110,9478)]
def c1006tree : CapTree := (.slab .leaf .leaf)
theorem c1006 : PaidIndex 34 1006 := by
  have sub : c1006bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1006bounds.Sublist Caps127u15.bounds)
  exact c1006tree.paid (domain := p127.wheel) (blocks := c1006bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1006 (by decide +kernel)
def c1009bounds : List (ℕ × ℕ) := [(44010,6169),(44430,6221),(44805,6281),(45285,6334),(45855,6402),(46500,6483),(47205,6575),(47895,6673),(48630,6771),(49470,6876),(50400,6993),(51510,7124),(52590,7262),(52740,7281),(52920,7310),(53295,7355),(53580,7397),(53655,7408),(54000,7458),(54345,7506),(54720,7554),(55155,7604),(55680,7667),(56235,7737),(56910,7816),(57675,7909),(58470,8015),(59385,8127),(60345,8254),(61470,8387),(62760,8543),(64050,8721),(64155,8737)]
def c1009tree : CapTree := (.slab .leaf .leaf)
theorem c1009 : PaidIndex 34 1009 := by
  have sub : c1009bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1009bounds.Sublist Caps127u15.bounds)
  exact c1009tree.paid (domain := p127.wheel) (blocks := c1009bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1009 (by decide +kernel)
def c1010bounds : List (ℕ × ℕ) := [(42375,5959),(42690,6002),(43005,6045),(43365,6089),(43770,6139),(44220,6198),(44730,6261),(45285,6334),(45945,6413),(46665,6507),(47385,6608),(48210,6712),(49050,6827),(50010,6948),(50550,7008),(50790,7039),(51015,7071),(51180,7083),(51345,7101),(51705,7149),(52095,7200),(52260,7219),(52545,7254),(52950,7317),(53385,7372),(53775,7433),(54240,7487),(54690,7549),(55245,7614),(55890,7693),(56670,7782),(57495,7891),(58425,8006),(59430,8132),(60540,8272),(61785,8428),(62550,8519)]
def c1010tree : CapTree := (.slab .leaf .leaf)
theorem c1010 : PaidIndex 34 1010 := by
  have sub : c1010bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1010bounds.Sublist Caps127u15.bounds)
  exact c1010tree.paid (domain := p127.wheel) (blocks := c1010bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1010 (by decide +kernel)
def c1011bounds : List (ℕ × ℕ) := [(40845,5761),(41145,5801),(41475,5844),(41790,5891),(42150,5934),(42540,5984),(42975,6041),(43440,6104),(44010,6169),(44670,6251),(45360,6343),(46185,6442),(47085,6559),(48045,6686),(48615,6769),(48780,6788),(48885,6810),(48960,6821),(49035,6825),(49170,6844),(49410,6865),(49650,6897),(49875,6931),(50040,6953),(50085,6964),(50340,6988),(50400,6993),(50775,7036),(51210,7089),(51705,7149),(52290,7219),(52845,7299),(53400,7374),(53985,7456),(54630,7537),(55395,7626),(56205,7734),(57135,7846),(58230,7976),(59415,8130),(60225,8234)]
def c1011tree : CapTree := (.slab .leaf .leaf)
theorem c1011 : PaidIndex 34 1011 := by
  have sub : c1011bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1011bounds.Sublist Caps127u15.bounds)
  exact c1011tree.paid (domain := p127.wheel) (blocks := c1011bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1011 (by decide +kernel)
def c1012bounds : List (ℕ × ℕ) := [(39285,5562),(39615,5588),(39930,5635),(40290,5681),(40650,5731),(41010,5783),(41430,5832),(41790,5891),(42255,5946),(42750,6012),(43260,6081),(43935,6154),(44670,6251),(45450,6356),(46335,6467),(46860,6534),(47040,6552),(47235,6580),(47280,6591),(47370,6607),(47520,6626),(47700,6647),(47880,6670),(48090,6695),(48330,6727),(48495,6746),(48555,6758),(48780,6788),(48960,6821),(49215,6848),(49500,6881),(49830,6922),(50130,6970),(50565,7011),(51090,7073),(51690,7145),(52350,7230),(52980,7323),(53670,7411),(54345,7506),(55140,7600),(56010,7713),(57030,7832),(57975,7948)]
def c1012tree : CapTree := (.slab .leaf .leaf)
theorem c1012 : PaidIndex 34 1012 := by
  have sub : c1012bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1012bounds.Sublist Caps127u15.bounds)
  exact c1012tree.paid (domain := p127.wheel) (blocks := c1012bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1012 (by decide +kernel)
def c1013bounds : List (ℕ × ℕ) := [(37860,5369),(38025,5392),(38220,5415),(38430,5442),(38655,5474),(38895,5506),(39120,5539),(39480,5571),(39840,5622),(40230,5672),(40635,5728),(41025,5786),(41475,5844),(41970,5908),(42480,5975),(43050,6049),(43635,6130),(44400,6216),(45195,6324),(45435,6354),(45960,6416),(46140,6438),(46560,6491),(46725,6519),(47205,6575),(47820,6665),(48525,6752),(49245,6852),(49530,6885),(49890,6934),(50040,6953),(50280,6984),(50790,7039),(50970,7067),(51075,7073),(51405,7111),(52050,7198),(52785,7289),(53505,7391),(54255,7491),(55110,7593),(55815,7688)]
def c1013tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1013 : PaidIndex 34 1013 := by
  have sub : c1013bounds ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : c1013bounds.Sublist Caps127u15.bounds)
  exact c1013tree.paid (domain := p127.wheel) (blocks := c1013bounds) (fun c h => Caps127u15.sound c (sub h)) 34 1013 (by decide +kernel)
def c1014bounds : List (ℕ × ℕ) := [(36840,5181),(37390,5253),(38010,5330),(38720,5420),(39480,5521),(40350,5629),(41280,5754),(42280,5885),(43410,6028),(43810,6077),(44310,6140),(44690,6189),(44860,6211),(45010,6231),(45420,6287),(46080,6366),(46840,6459),(47670,6566),(48560,6683),(49500,6805),(50570,6939),(51750,7088),(53150,7255),(53740,7339)]
def c1014tree : CapTree := (.slab .leaf .leaf)
theorem c1014 : PaidIndex 34 1014 := by
  have sub : c1014bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1014bounds.Sublist Caps127u10.bounds)
  exact c1014tree.paid (domain := p127.wheel) (blocks := c1014bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1014 (by decide +kernel)
def c1015bounds : List (ℕ × ℕ) := [(35530,5010),(36060,5084),(36700,5159),(37380,5250),(38110,5348),(38950,5453),(39860,5573),(40900,5703),(42070,5851),(42210,5872),(42700,5936),(43220,6006),(43350,6018),(43360,6020),(43820,6079),(44480,6163),(45220,6256),(46030,6359),(46960,6474),(48000,6604),(49090,6750),(50260,6904),(51590,7069),(51730,7088)]
def c1015tree : CapTree := (.slab .leaf .leaf)
theorem c1015 : PaidIndex 34 1015 := by
  have sub : c1015bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1015bounds.Sublist Caps127u10.bounds)
  exact c1015tree.paid (domain := p127.wheel) (blocks := c1015bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1015 (by decide +kernel)
def c1016bounds : List (ℕ × ℕ) := [(34230,4836),(34750,4904),(35300,4979),(35840,5058),(36440,5133),(37140,5220),(37970,5322),(38880,5441),(39850,5571),(40610,5666),(40990,5710),(41050,5720),(41530,5781),(41770,5816),(42060,5848),(42600,5923),(43190,6001),(43840,6083),(44590,6173),(45390,6281),(46290,6392),(47250,6520),(48390,6656),(49610,6815),(49810,6845)]
def c1016tree : CapTree := (.slab .leaf .leaf)
theorem c1016 : PaidIndex 34 1016 := by
  have sub : c1016bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1016bounds.Sublist Caps127u10.bounds)
  exact c1016tree.paid (domain := p127.wheel) (blocks := c1016bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1016 (by decide +kernel)
def c1017bounds : List (ℕ × ℕ) := [(32940,4671),(33350,4728),(33870,4786),(34410,4861),(35040,4939),(35620,5028),(36300,5112),(37090,5209),(37970,5322),(38940,5449),(39070,5469),(39420,5512),(39750,5562),(39970,5587),(40150,5608),(40240,5622),(40600,5664),(41100,5726),(41660,5798),(42230,5878),(42880,5957),(43610,6049),(44400,6152),(45290,6265),(46280,6390),(47340,6529),(47950,6598)]
def c1017tree : CapTree := (.slab .leaf .leaf)
theorem c1017 : PaidIndex 34 1017 := by
  have sub : c1017bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1017bounds.Sublist Caps127u10.bounds)
  exact c1017tree.paid (domain := p127.wheel) (blocks := c1017bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1017 (by decide +kernel)
def c1018bounds : List (ℕ × ℕ) := [(31680,4513),(32060,4558),(32480,4613),(32940,4671),(33440,4740),(34040,4811),(34690,4897),(35380,4990),(36090,5091),(36960,5191),(37640,5280),(37920,5317),(37980,5324),(38330,5372),(38730,5422),(38760,5424),(39170,5478),(39620,5541),(40120,5604),(40670,5674),(41270,5753),(41970,5836),(42700,5936),(43560,6038),(44470,6162),(45430,6290),(46160,6375)]
def c1018tree : CapTree := (.slab .leaf .leaf)
theorem c1018 : PaidIndex 34 1018 := by
  have sub : c1018bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1018bounds.Sublist Caps127u10.bounds)
  exact c1018tree.paid (domain := p127.wheel) (blocks := c1018bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1018 (by decide +kernel)
def c1019bounds : List (ℕ × ℕ) := [(30560,4363),(30900,4409),(31290,4459),(31680,4513),(32150,4572),(32640,4640),(33220,4709),(33900,4792),(34650,4889),(35440,5000),(36180,5102),(36300,5112),(36440,5133),(36760,5169),(37120,5215),(37290,5239),(37340,5244),(37530,5266),(37980,5324),(38460,5387),(38970,5456),(39550,5528),(40190,5611),(40890,5702),(41670,5800),(42480,5912),(43400,6026),(44420,6156),(44440,6160)]
def c1019tree : CapTree := (.slab .leaf .leaf)
theorem c1019 : PaidIndex 34 1019 := by
  have sub : c1019bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1019bounds.Sublist Caps127u10.bounds)
  exact c1019tree.paid (domain := p127.wheel) (blocks := c1019bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1019 (by decide +kernel)
def c1020bounds : List (ℕ × ℕ) := [(29340,4208),(29550,4236),(29820,4266),(30120,4305),(30450,4349),(30840,4397),(31240,4452),(31660,4510),(32140,4570),(32680,4641),(33300,4719),(34010,4808),(34810,4910),(34870,4918),(35110,4949),(35320,4983),(35550,5013),(35610,5026),(35780,5046),(35970,5072),(36020,5079),(36300,5112),(36630,5152),(36990,5199),(37380,5250),(37850,5306),(38330,5372),(38880,5441),(39460,5519),(40080,5600),(40760,5689),(41550,5785),(42410,5898),(42790,5946)]
def c1020tree : CapTree := (.slab .leaf .leaf)
theorem c1020 : PaidIndex 34 1020 := by
  have sub : c1020bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1020bounds.Sublist Caps127u10.bounds)
  exact c1020tree.paid (domain := p127.wheel) (blocks := c1020bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1020 (by decide +kernel)
def c1021bounds : List (ℕ × ℕ) := [(28320,4067),(28530,4099),(28760,4130),(29000,4163),(29290,4198),(29610,4240),(29970,4286),(30330,4338),(30780,4389),(31260,4455),(31770,4525),(32350,4598),(33000,4681),(33520,4750),(33720,4770),(33750,4776),(33950,4798),(34210,4831),(34470,4866),(34620,4885),(34660,4893),(34750,4904),(35070,4945),(35380,4990),(35680,5035),(36000,5077),(36380,5123),(36810,5175),(37280,5237),(37840,5304),(38440,5384),(39070,5469),(39730,5560),(40520,5654),(41190,5742)]
def c1021tree : CapTree := (.slab .leaf .leaf)
theorem c1021 : PaidIndex 34 1021 := by
  have sub : c1021bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1021bounds.Sublist Caps127u10.bounds)
  exact c1021tree.paid (domain := p127.wheel) (blocks := c1021bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1021 (by decide +kernel)
def c1022bounds : List (ℕ × ℕ) := [(27600,3974),(27780,4001),(28000,4028),(28260,4059),(28520,4097),(28780,4134),(29050,4173),(29360,4212),(29750,4256),(30170,4312),(30650,4375),(31200,4443),(31760,4523),(32390,4604),(32680,4641),(32780,4657),(32940,4671),(33100,4695),(33120,4697),(33280,4718),(33390,4733),(33450,4742),(33710,4767),(33990,4805),(34270,4844),(34620,4885),(34990,4934),(35370,4988),(35750,5041),(36140,5096),(36630,5152),(37140,5220),(37760,5294),(38430,5382),(39170,5478),(39660,5546)]
def c1022tree : CapTree := (.slab .leaf .leaf)
theorem c1022 : PaidIndex 34 1022 := by
  have sub : c1022bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1022bounds.Sublist Caps127u10.bounds)
  exact c1022tree.paid (domain := p127.wheel) (blocks := c1022bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1022 (by decide +kernel)
def c1023bounds : List (ℕ × ℕ) := [(27270,3933),(27470,3958),(27670,3988),(27910,4018),(28180,4051),(28470,4092),(28780,4134),(29120,4179),(29480,4228),(29910,4280),(30390,4343),(30910,4412),(31500,4484),(32160,4573),(32300,4589),(32430,4610),(32560,4628),(32570,4630),(32710,4647),(32910,4668),(33120,4697),(33330,4725),(33600,4756),(33940,4796),(34270,4844),(34650,4889),(35070,4945),(35460,5004),(35850,5060),(36320,5117),(36870,5183),(37490,5263),(38130,5350),(38670,5415)]
def c1023tree : CapTree := (.slab .leaf .leaf)
theorem c1023 : PaidIndex 34 1023 := by
  have sub : c1023bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1023bounds.Sublist Caps127u10.bounds)
  exact c1023tree.paid (domain := p127.wheel) (blocks := c1023bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1023 (by decide +kernel)
def c1024bounds : List (ℕ × ℕ) := [(26330,3801),(26580,3833),(26830,3869),(27100,3906),(27340,3945),(27630,3980),(27970,4022),(28350,4071),(28750,4128),(29190,4184),(29700,4247),(30240,4322),(30870,4402),(31130,4433),(31260,4455),(31430,4474),(31550,4495),(31560,4497),(31690,4516),(31860,4536),(32060,4558),(32160,4573),(32300,4589),(32530,4622),(32770,4656),(33070,4690),(33390,4733),(33760,4778),(34210,4831),(34680,4895),(35210,4964),(35730,5039),(36300,5112),(36970,5195),(37740,5292),(38180,5357)]
def c1024tree : CapTree := (.slab .leaf .leaf)
theorem c1024 : PaidIndex 34 1024 := by
  have sub : c1024bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1024bounds.Sublist Caps127u10.bounds)
  exact c1024tree.paid (domain := p127.wheel) (blocks := c1024bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1024 (by decide +kernel)
def c1025bounds : List (ℕ × ℕ) := [(25320,3676),(25500,3696),(25700,3724),(25920,3751),(26160,3785),(26470,3820),(26810,3864),(27150,3915),(27510,3965),(27900,4015),(28360,4074),(28820,4140),(29340,4208),(29950,4284),(30070,4299),(30190,4317),(30310,4334),(30460,4351),(30640,4373),(30840,4397),(30980,4417),(31090,4427),(31360,4463),(31590,4502),(31850,4535),(32150,4572),(32500,4615),(32890,4664),(33300,4719),(33770,4780),(34290,4848),(34890,4920),(35520,5009),(36160,5099),(36760,5169)]
def c1025tree : CapTree := (.slab .leaf .leaf)
theorem c1025 : PaidIndex 34 1025 := by
  have sub : c1025bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1025bounds.Sublist Caps127u10.bounds)
  exact c1025tree.paid (domain := p127.wheel) (blocks := c1025bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1025 (by decide +kernel)
def c1026bounds : List (ℕ × ℕ) := [(24450,3552),(24660,3578),(24880,3609),(25110,3642),(25310,3674),(25570,3705),(25890,3743),(26200,3790),(26600,3835),(27000,3894),(27410,3951),(27860,4012),(28390,4077),(28790,4136),(28830,4143),(28890,4148),(28930,4155),(28940,4157),(29010,4164),(29050,4173),(29160,4180),(29280,4196),(29370,4213),(29470,4226),(29540,4234),(29610,4240),(29780,4260),(29850,4272),(29950,4284),(30130,4309),(30310,4334),(30510,4359),(30780,4389),(31110,4429),(31460,4477),(31800,4527),(32170,4576),(32560,4628),(33020,4685),(33520,4750),(34120,4823),(34810,4910),(35390,4992)]
def c1026tree : CapTree := (.slab .leaf .leaf)
theorem c1026 : PaidIndex 34 1026 := by
  have sub : c1026bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1026bounds.Sublist Caps127u10.bounds)
  exact c1026tree.paid (domain := p127.wheel) (blocks := c1026bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1026 (by decide +kernel)
def c1027bounds : List (ℕ × ℕ) := [(23590,3434),(23760,3462),(23950,3488),(24210,3516),(24450,3552),(24720,3589),(24970,3629),(25250,3665),(25570,3705),(25920,3751),(26360,3805),(26830,3869),(27280,3937),(27760,3997),(27800,4005),(27860,4012),(27930,4020),(28000,4028),(28100,4040),(28230,4053),(28360,4074),(28400,4081),(28470,4092),(28590,4108),(28710,4126),(28760,4130),(28830,4143),(28950,4158),(29090,4176),(29290,4198),(29470,4226),(29720,4252),(29980,4288),(30270,4326),(30610,4367),(30980,4417),(31410,4471),(31830,4533),(32310,4591),(32830,4662),(33420,4738),(34070,4815)]
def c1027tree : CapTree := (.slab .leaf .leaf)
theorem c1027 : PaidIndex 34 1027 := by
  have sub : c1027bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1027bounds.Sublist Caps127u10.bounds)
  exact c1027tree.paid (domain := p127.wheel) (blocks := c1027bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1027 (by decide +kernel)
def c1028bounds : List (ℕ × ℕ) := [(22680,3313),(22820,3333),(22970,3355),(23140,3378),(23340,3403),(23580,3431),(23810,3468),(24030,3499),(24290,3533),(24610,3572),(24910,3618),(25240,3663),(25620,3712),(26050,3768),(26570,3831),(26750,3857),(26820,3867),(26880,3876),(26950,3886),(27010,3895),(27090,3903),(27100,3906),(27150,3915),(27220,3925),(27270,3933),(27330,3942),(27410,3951),(27490,3963),(27600,3974),(27650,3984),(27690,3990),(27700,3991),(27790,4003),(27910,4018),(28030,4035),(28180,4051),(28360,4074),(28530,4099),(28690,4123),(28890,4148),(29090,4176),(29320,4204),(29560,4239),(29850,4272),(30180,4315),(30560,4363),(30980,4417),(31470,4479),(32010,4549),(32560,4628),(32800,4659)]
def c1028tree : CapTree := (.slab .leaf .leaf)
theorem c1028 : PaidIndex 34 1028 := by
  have sub : c1028bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1028bounds.Sublist Caps127u10.bounds)
  exact c1028tree.paid (domain := p127.wheel) (blocks := c1028bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1028 (by decide +kernel)
def c1029bounds : List (ℕ × ℕ) := [(21860,3204),(21990,3223),(22140,3243),(22290,3264),(22420,3287),(22590,3306),(22810,3331),(23050,3363),(23310,3397),(23590,3434),(23880,3479),(24230,3521),(24620,3573),(24990,3631),(25410,3685),(25900,3747),(25950,3757),(26280,3793),(26460,3817),(26670,3842),(26690,3845),(27060,3898),(27450,3956),(27860,4012),(28180,4051),(28350,4071),(28420,4083),(28670,4120),(28830,4143),(28930,4155),(29030,4169),(29260,4194),(29610,4240),(30000,4292),(30450,4349),(30920,4414),(31480,4481),(31580,4502)]
def c1029tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1029 : PaidIndex 34 1029 := by
  have sub : c1029bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1029bounds.Sublist Caps127u10.bounds)
  exact c1029tree.paid (domain := p127.wheel) (blocks := c1029bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1029 (by decide +kernel)
def c1030bounds : List (ℕ × ℕ) := [(21590,3170),(21710,3187),(21870,3206),(22040,3230),(22210,3255),(22390,3280),(22590,3306),(22830,3336),(23100,3371),(23400,3411),(23710,3455),(24080,3502),(24470,3556),(24900,3614),(25330,3677),(25420,3686),(25440,3689),(25460,3692),(25500,3696),(25550,3700),(25590,3709),(25630,3715),(25690,3721),(25710,3725),(25760,3729),(25870,3739),(25940,3755),(26020,3765),(26110,3778),(26200,3790),(26350,3804),(26530,3826),(26730,3852),(26890,3880),(27090,3903),(27270,3933),(27470,3958),(27670,3988),(27900,4015),(28180,4051),(28450,4090),(28760,4130),(29080,4175),(29450,4222),(29860,4275),(30310,4334),(30400,4344)]
def c1030tree : CapTree := (.slab .leaf .leaf)
theorem c1030 : PaidIndex 34 1030 := by
  have sub : c1030bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1030bounds.Sublist Caps127u10.bounds)
  exact c1030tree.paid (domain := p127.wheel) (blocks := c1030bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1030 (by decide +kernel)
def c1031bounds : List (ℕ × ℕ) := [(21120,3098),(21290,3123),(21450,3148),(21590,3170),(21730,3192),(21900,3212),(22080,3236),(22290,3264),(22490,3296),(22730,3324),(23040,3361),(23350,3406),(23700,3452),(24090,3503),(24530,3562),(24960,3627),(24970,3629),(25230,3660),(25390,3684),(25540,3698),(25890,3743),(26290,3795),(26730,3852),(27140,3913),(27180,3917),(27340,3945),(27600,3974),(27610,3977),(27860,4012),(28170,4049),(28500,4095),(28830,4143),(29220,4190),(29700,4247),(30020,4295)]
def c1031tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1031 : PaidIndex 34 1031 := by
  have sub : c1031bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1031bounds.Sublist Caps127u10.bounds)
  exact c1031tree.paid (domain := p127.wheel) (blocks := c1031bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1031 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1006, c1006⟩,⟨1009, c1009⟩,⟨1010, c1010⟩,⟨1011, c1011⟩,⟨1012, c1012⟩,⟨1013, c1013⟩,⟨1014, c1014⟩,⟨1015, c1015⟩,⟨1016, c1016⟩,⟨1017, c1017⟩,⟨1018, c1018⟩,⟨1019, c1019⟩,⟨1020, c1020⟩,⟨1021, c1021⟩,⟨1022, c1022⟩,⟨1023, c1023⟩,⟨1024, c1024⟩,⟨1025, c1025⟩,⟨1026, c1026⟩,⟨1027, c1027⟩,⟨1028, c1028⟩,⟨1029, c1029⟩,⟨1030, c1030⟩,⟨1031, c1031⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1032bounds : List (ℕ × ℕ) := [(20270,2990),(20310,2998),(20370,3006),(20430,3014),(20500,3023),(20590,3033),(20720,3048),(20830,3066),(20980,3083),(21180,3105),(21360,3135),(21540,3162),(21710,3187),(21900,3212),(22120,3241),(22360,3274),(22660,3310),(22920,3352),(23280,3393),(23670,3446),(24030,3499),(24090,3503),(24260,3527),(24520,3560),(24550,3566),(24770,3599),(24800,3599),(25060,3640),(25330,3677),(25670,3717),(26020,3765),(26070,3771),(26280,3793),(26460,3817),(26500,3824),(26740,3855),(26920,3882),(26980,3891),(27220,3925),(27480,3960),(27770,3999),(28100,4040),(28440,4087),(28810,4138),(29250,4192),(29270,4196)]
def c1032tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1032 : PaidIndex 34 1032 := by
  have sub : c1032bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1032bounds.Sublist Caps127u10.bounds)
  exact c1032tree.paid (domain := p127.wheel) (blocks := c1032bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1032 (by decide +kernel)
def c1033bounds : List (ℕ × ℕ) := [(19550,2887),(19610,2899),(19660,2907),(19720,2914),(19800,2922),(19870,2936),(19950,2946),(20040,2956),(20160,2972),(20270,2990),(20370,3006),(20480,3021),(20610,3037),(20790,3056),(20980,3083),(21210,3111),(21420,3145),(21660,3177),(21900,3212),(22160,3246),(22410,3284),(22720,3322),(23070,3367),(23140,3378),(23320,3401),(23500,3420),(23570,3429),(23770,3465),(23860,3475),(24010,3495),(24270,3529),(24570,3568),(24890,3611),(25060,3640),(25170,3652),(25230,3660),(25270,3668),(25390,3684),(25550,3700),(25590,3709),(25710,3725),(25900,3747),(25930,3754),(26100,3776),(26360,3805),(26670,3842),(26970,3888),(27260,3932),(27600,3974),(27980,4024),(28180,4051)]
def c1033tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1033 : PaidIndex 34 1033 := by
  have sub : c1033bounds ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : c1033bounds.Sublist Caps127u10.bounds)
  exact c1033tree.paid (domain := p127.wheel) (blocks := c1033bounds) (fun c h => Caps127u10.sound c (sub h)) 34 1033 (by decide +kernel)
def c1034bounds : List (ℕ × ℕ) := [(18856,2737),(18924,2750),(18984,2759),(19068,2769),(19192,2781),(19308,2799),(19424,2816),(19528,2833),(19644,2848),(19800,2865),(19940,2888),(20104,2908),(20272,2932),(20448,2957),(20652,2982),(20888,3012),(21180,3046),(21480,3089),(21816,3133),(22180,3182),(22548,3235),(22972,3289),(23492,3351),(24052,3426),(24684,3508),(25344,3600),(26088,3697),(26948,3805),(27124,3832)]
def c1034tree : CapTree := .leaf
theorem c1034 : PaidIndex 34 1034 := by
  have sub : c1034bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1034bounds.Sublist Caps127u4.bounds)
  exact c1034tree.paid (domain := p127.wheel) (blocks := c1034bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1034 (by decide +kernel)
def c1035bounds : List (ℕ × ℕ) := [(18160,2644),(18228,2654),(18300,2664),(18416,2675),(18528,2692),(18636,2708),(18760,2724),(18868,2742),(18972,2758),(19128,2772),(19280,2796),(19440,2818),(19596,2841),(19780,2864),(19956,2891),(20172,2917),(20376,2948),(20616,2978),(20916,3013),(21260,3057),(21608,3107),(21992,3158),(22432,3214),(22900,3279),(23444,3347),(24060,3427),(24752,3517),(25484,3618),(26112,3699)]
def c1035tree : CapTree := .leaf
theorem c1035 : PaidIndex 34 1035 := by
  have sub : c1035bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1035bounds.Sublist Caps127u4.bounds)
  exact c1035tree.paid (domain := p127.wheel) (blocks := c1035bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1035 (by decide +kernel)
def c1036bounds : List (ℕ × ℕ) := [(17492,2554),(17532,2562),(17588,2568),(17648,2576),(17700,2584),(17736,2591),(17776,2597),(17836,2603),(17912,2612),(18000,2622),(18108,2636),(18216,2652),(18336,2668),(18484,2685),(18632,2707),(18808,2729),(18944,2754),(19160,2774),(19356,2806),(19540,2835),(19748,2862),(19956,2891),(20208,2923),(20484,2960),(20808,3000),(21180,3046),(21560,3102),(21992,3158),(22476,3221),(22988,3292),(23604,3367),(24304,3457),(25068,3560),(25140,3573)]
def c1036tree : CapTree := .leaf
theorem c1036 : PaidIndex 34 1036 := by
  have sub : c1036bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1036bounds.Sublist Caps127u4.bounds)
  exact c1036tree.paid (domain := p127.wheel) (blocks := c1036bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1036 (by decide +kernel)
def c1037bounds : List (ℕ × ℕ) := [(17128,2507),(17492,2554),(17896,2608),(18340,2669),(18844,2735),(19392,2810),(19956,2891),(20076,2901),(20352,2943),(20548,2968),(20656,2983),(21032,3028),(21440,3083),(21888,3143),(22400,3209),(22920,3283),(23548,3359),(24204,3441)]
def c1037tree : CapTree := (.slab .leaf .leaf)
theorem c1037 : PaidIndex 34 1037 := by
  have sub : c1037bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1037bounds.Sublist Caps127u4.bounds)
  exact c1037tree.paid (domain := p127.wheel) (blocks := c1037bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1037 (by decide +kernel)
def c1038bounds : List (ℕ × ℕ) := [(16500,2422),(16828,2466),(17208,2515),(17620,2571),(18096,2633),(18612,2704),(19192,2781),(19328,2801),(19576,2839),(19792,2865),(19880,2876),(20188,2920),(20540,2966),(20932,3017),(21384,3075),(21872,3141),(22424,3213),(23016,3294),(23300,3331)]
def c1038tree : CapTree := (.slab .leaf .leaf)
theorem c1038 : PaidIndex 34 1038 := by
  have sub : c1038bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1038bounds.Sublist Caps127u4.bounds)
  exact c1038tree.paid (domain := p127.wheel) (blocks := c1038bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1038 (by decide +kernel)
def c1039bounds : List (ℕ × ℕ) := [(15876,2339),(16172,2377),(16496,2421),(16860,2470),(17264,2524),(17700,2584),(18192,2650),(18604,2703),(18760,2724),(18856,2737),(19068,2769),(19164,2775),(19452,2820),(19772,2863),(20128,2910),(20504,2963),(20936,3018),(21432,3082),(21980,3155),(22432,3214)]
def c1039tree : CapTree := (.slab .leaf .leaf)
theorem c1039 : PaidIndex 34 1039 := by
  have sub : c1039bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1039bounds.Sublist Caps127u4.bounds)
  exact c1039tree.paid (domain := p127.wheel) (blocks := c1039bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1039 (by decide +kernel)
def c1040bounds : List (ℕ × ℕ) := [(15280,2260),(15552,2293),(15840,2334),(16172,2377),(16528,2427),(16912,2480),(17368,2538),(17864,2606),(17904,2610),(18140,2641),(18368,2671),(18424,2676),(18704,2718),(18984,2759),(19328,2801),(19668,2851),(20076,2901),(20500,2962),(21000,3024),(21520,3098),(21596,3105)]
def c1040tree : CapTree := (.slab .leaf .leaf)
theorem c1040 : PaidIndex 34 1040 := by
  have sub : c1040bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1040bounds.Sublist Caps127u4.bounds)
  exact c1040tree.paid (domain := p127.wheel) (blocks := c1040bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1040 (by decide +kernel)
def c1041bounds : List (ℕ × ℕ) := [(14740,2186),(14988,2220),(15264,2256),(15580,2299),(15920,2346),(16308,2397),(16756,2456),(17260,2523),(17496,2555),(17696,2584),(17732,2590),(18024,2625),(18336,2668),(18660,2713),(18996,2762),(19404,2811),(19856,2873),(20312,2939),(20792,2995)]
def c1041tree : CapTree := (.slab .leaf .leaf)
theorem c1041 : PaidIndex 34 1041 := by
  have sub : c1041bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1041bounds.Sublist Caps127u4.bounds)
  exact c1041tree.paid (domain := p127.wheel) (blocks := c1041bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1041 (by decide +kernel)
def c1042bounds : List (ℕ × ℕ) := [(14220,2111),(14448,2145),(14700,2179),(14948,2218),(15252,2255),(15588,2301),(15948,2352),(16388,2406),(16596,2435),(16784,2461),(16868,2472),(16976,2489),(17048,2499),(17232,2518),(17500,2556),(17768,2595),(18104,2635),(18484,2685),(18864,2741),(19296,2798),(19748,2862),(20016,2893)]
def c1042tree : CapTree := (.slab .leaf .leaf)
theorem c1042 : PaidIndex 34 1042 := by
  have sub : c1042bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1042bounds.Sublist Caps127u4.bounds)
  exact c1042tree.paid (domain := p127.wheel) (blocks := c1042bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1042 (by decide +kernel)
def c1043bounds : List (ℕ × ℕ) := [(13684,2038),(13896,2067),(14116,2099),(14376,2133),(14644,2172),(14916,2211),(15236,2253),(15592,2302),(15932,2349),(16000,2356),(16060,2366),(16212,2385),(16396,2408),(16424,2413),(16596,2435),(16820,2465),(17044,2498),(17316,2531),(17632,2572),(17972,2619),(18340,2669),(18760,2724),(19224,2786),(19272,2793)]
def c1043tree : CapTree := (.slab .leaf .leaf)
theorem c1043 : PaidIndex 34 1043 := by
  have sub : c1043bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1043bounds.Sublist Caps127u4.bounds)
  exact c1043tree.paid (domain := p127.wheel) (blocks := c1043bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1043 (by decide +kernel)
def c1044bounds : List (ℕ × ℕ) := [(13356,1994),(13584,2023),(13820,2057),(14076,2092),(14368,2132),(14676,2175),(15000,2223),(15384,2272),(15576,2297),(15736,2319),(15800,2330),(15820,2331),(15892,2343),(16060,2366),(16252,2391),(16476,2420),(16708,2453),(16968,2487),(17280,2526),(17640,2573),(18028,2626),(18480,2684),(18552,2697)]
def c1044tree : CapTree := (.slab .leaf .leaf)
theorem c1044 : PaidIndex 34 1044 := by
  have sub : c1044bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1044bounds.Sublist Caps127u4.bounds)
  exact c1044tree.paid (domain := p127.wheel) (blocks := c1044bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1044 (by decide +kernel)
def c1045bounds : List (ℕ × ℕ) := [(13172,1969),(13364,1996),(13584,2023),(13824,2058),(14080,2094),(14376,2133),(14688,2178),(15008,2225),(15360,2270),(15400,2274),(15432,2279),(15516,2288),(15688,2311),(15848,2336),(16036,2360),(16228,2388),(16448,2417),(16684,2450),(16952,2485),(17276,2525),(17640,2573),(18028,2626),(18088,2633)]
def c1045tree : CapTree := (.slab .leaf .leaf)
theorem c1045 : PaidIndex 34 1045 := by
  have sub : c1045bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1045bounds.Sublist Caps127u4.bounds)
  exact c1045tree.paid (domain := p127.wheel) (blocks := c1045bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1045 (by decide +kernel)
def c1046bounds : List (ℕ × ℕ) := [(12684,1902),(12852,1924),(13032,1950),(13216,1977),(13440,2005),(13684,2038),(13960,2076),(14260,2118),(14568,2163),(14772,2188),(14860,2203),(14908,2210),(14940,2216),(15028,2228),(15148,2241),(15240,2254),(15276,2259),(15428,2278),(15588,2301),(15780,2325),(15972,2353),(16200,2382),(16444,2416),(16704,2452),(16984,2491),(17320,2533),(17692,2583),(17860,2606)]
def c1046tree : CapTree := (.slab .leaf .leaf)
theorem c1046 : PaidIndex 34 1046 := by
  have sub : c1046bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1046bounds.Sublist Caps127u4.bounds)
  exact c1046tree.paid (domain := p127.wheel) (blocks := c1046bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1046 (by decide +kernel)
def c1047bounds : List (ℕ × ℕ) := [(12256,1840),(12432,1866),(12616,1893),(12824,1921),(13064,1953),(13324,1988),(13620,2029),(13952,2074),(14252,2117),(14324,2125),(14376,2133),(14488,2152),(14604,2169),(14684,2177),(14740,2186),(14884,2207),(15028,2228),(15208,2250),(15420,2276),(15672,2308),(15920,2346),(16200,2382),(16516,2425),(16868,2472),(17196,2514)]
def c1047tree : CapTree := (.slab .leaf .leaf)
theorem c1047 : PaidIndex 34 1047 := by
  have sub : c1047bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1047bounds.Sublist Caps127u4.bounds)
  exact c1047tree.paid (domain := p127.wheel) (blocks := c1047bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1047 (by decide +kernel)
def c1048bounds : List (ℕ × ℕ) := [(11760,1777),(11920,1794),(12088,1819),(12288,1844),(12488,1875),(12700,1905),(12952,1938),(13200,1975),(13500,2014),(13712,2044),(13820,2057),(13844,2060),(13948,2073),(14076,2092),(14144,2102),(14220,2111),(14376,2133),(14520,2156),(14688,2178),(14860,2203),(15040,2229),(15264,2256),(15520,2289),(15792,2328),(16092,2369),(16440,2414),(16556,2431)]
def c1048tree : CapTree := (.slab .leaf .leaf)
theorem c1048 : PaidIndex 34 1048 := by
  have sub : c1048bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1048bounds.Sublist Caps127u4.bounds)
  exact c1048tree.paid (domain := p127.wheel) (blocks := c1048bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1048 (by decide +kernel)
def c1049bounds : List (ℕ × ℕ) := [(11368,1720),(11512,1741),(11684,1763),(11888,1790),(12104,1821),(12340,1854),(12604,1890),(12908,1931),(13200,1975),(13216,1977),(13324,1988),(13440,2005),(13584,2023),(13628,2031),(13716,2045),(13876,2065),(14044,2089),(14240,2115),(14440,2143),(14672,2174),(14896,2209),(15156,2243),(15456,2281),(15788,2327),(15940,2351)]
def c1049tree : CapTree := (.slab .leaf .leaf)
theorem c1049 : PaidIndex 34 1049 := by
  have sub : c1049bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1049bounds.Sublist Caps127u4.bounds)
  exact c1049tree.paid (domain := p127.wheel) (blocks := c1049bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1049 (by decide +kernel)
def c1050bounds : List (ℕ × ℕ) := [(10912,1658),(11032,1671),(11136,1690),(11260,1706),(11400,1725),(11556,1746),(11720,1770),(11924,1795),(12124,1826),(12356,1857),(12616,1893),(12696,1904),(12760,1912),(12824,1921),(12908,1931),(12912,1932),(12992,1944),(13080,1955),(13128,1962),(13172,1969),(13292,1983),(13400,2001),(13540,2018),(13684,2038),(13844,2060),(14020,2085),(14220,2111),(14428,2141),(14644,2172),(14872,2205),(15116,2239),(15344,2269)]
def c1050tree : CapTree := (.slab .leaf .leaf)
theorem c1050 : PaidIndex 34 1050 := by
  have sub : c1050bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1050bounds.Sublist Caps127u4.bounds)
  exact c1050tree.paid (domain := p127.wheel) (blocks := c1050bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1050 (by decide +kernel)
def c1051bounds : List (ℕ × ℕ) := [(10588,1609),(10740,1632),(10900,1656),(11076,1680),(11268,1708),(11476,1737),(11716,1769),(12000,1806),(12292,1845),(12324,1850),(12396,1862),(12508,1879),(12628,1896),(12648,1897),(12772,1914),(12944,1936),(13128,1962),(13332,1990),(13560,2021),(13808,2055),(14076,2092),(14376,2133),(14700,2179),(14772,2188)]
def c1051tree : CapTree := (.slab .leaf .leaf)
theorem c1051 : PaidIndex 34 1051 := by
  have sub : c1051bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1051bounds.Sublist Caps127u4.bounds)
  exact c1051tree.paid (domain := p127.wheel) (blocks := c1051bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1051 (by decide +kernel)
def c1052bounds : List (ℕ × ℕ) := [(10440,1589),(10588,1609),(10740,1632),(10900,1656),(11076,1680),(11268,1708),(11476,1737),(11716,1769),(12000,1806),(12112,1823),(12184,1828),(12228,1836),(12336,1853),(12456,1870),(12572,1888),(12700,1905),(12856,1925),(13024,1948),(13192,1974),(13380,1998),(13612,2028),(13864,2063),(14128,2101),(14220,2111)]
def c1052tree : CapTree := (.slab .leaf .leaf)
theorem c1052 : PaidIndex 34 1052 := by
  have sub : c1052bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1052bounds.Sublist Caps127u4.bounds)
  exact c1052tree.paid (domain := p127.wheel) (blocks := c1052bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1052 (by decide +kernel)
def c1053bounds : List (ℕ × ℕ) := [(10152,1551),(10276,1566),(10420,1585),(10584,1607),(10748,1633),(10912,1658),(11088,1682),(11288,1710),(11512,1741),(11744,1776),(11764,1779),(11820,1784),(11908,1792),(12000,1806),(12032,1809),(12096,1820),(12212,1834),(12332,1852),(12456,1870),(12600,1889),(12752,1911),(12936,1934),(13128,1962),(13344,1991),(13584,2023),(13844,2060),(14044,2089)]
def c1053tree : CapTree := (.slab .leaf .leaf)
theorem c1053 : PaidIndex 34 1053 := by
  have sub : c1053bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1053bounds.Sublist Caps127u4.bounds)
  exact c1053tree.paid (domain := p127.wheel) (blocks := c1053bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1053 (by decide +kernel)
def c1054bounds : List (ℕ × ℕ) := [(9816,1502),(9960,1521),(10092,1543),(10252,1564),(10440,1589),(10664,1618),(10884,1652),(11116,1687),(11376,1722),(11452,1733),(11536,1744),(11620,1757),(11684,1763),(11720,1770),(11736,1774),(11820,1784),(11944,1801),(12088,1819),(12264,1841),(12448,1868),(12628,1896),(12852,1924),(13092,1958),(13356,1994),(13664,2035),(13692,2041)]
def c1054tree : CapTree := (.slab .leaf .leaf)
theorem c1054 : PaidIndex 34 1054 := by
  have sub : c1054bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1054bounds.Sublist Caps127u4.bounds)
  exact c1054tree.paid (domain := p127.wheel) (blocks := c1054bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1054 (by decide +kernel)
def c1055bounds : List (ℕ × ℕ) := [(9432,1450),(9528,1463),(9644,1478),(9780,1496),(9944,1517),(10084,1542),(10252,1564),(10444,1590),(10672,1619),(10896,1655),(10932,1660),(10980,1666),(11052,1674),(11104,1685),(11136,1690),(11160,1693),(11228,1701),(11300,1712),(11308,1714),(11380,1723),(11460,1735),(11564,1747),(11684,1763),(11772,1781),(11924,1795),(12084,1818),(12268,1842),(12456,1870),(12668,1899),(12908,1931),(13164,1968),(13180,1972)]
def c1055tree : CapTree := (.slab .leaf .leaf)
theorem c1055 : PaidIndex 34 1055 := by
  have sub : c1055bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1055bounds.Sublist Caps127u4.bounds)
  exact c1055tree.paid (domain := p127.wheel) (blocks := c1055bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1055 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1032, c1032⟩,⟨1033, c1033⟩,⟨1034, c1034⟩,⟨1035, c1035⟩,⟨1036, c1036⟩,⟨1037, c1037⟩,⟨1038, c1038⟩,⟨1039, c1039⟩,⟨1040, c1040⟩,⟨1041, c1041⟩,⟨1042, c1042⟩,⟨1043, c1043⟩,⟨1044, c1044⟩,⟨1045, c1045⟩,⟨1046, c1046⟩,⟨1047, c1047⟩,⟨1048, c1048⟩,⟨1049, c1049⟩,⟨1050, c1050⟩,⟨1051, c1051⟩,⟨1052, c1052⟩,⟨1053, c1053⟩,⟨1054, c1054⟩,⟨1055, c1055⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1056bounds : List (ℕ × ℕ) := [(9092,1404),(9204,1417),(9320,1434),(9452,1453),(9604,1473),(9784,1497),(9972,1525),(10176,1554),(10424,1586),(10584,1607),(10680,1621),(10700,1625),(10768,1636),(10852,1650),(10892,1654),(10964,1663),(11076,1680),(11196,1697),(11328,1715),(11464,1736),(11616,1756),(11768,1780),(11976,1803),(12224,1835),(12480,1873),(12692,1904)]
def c1056tree : CapTree := (.slab .leaf .leaf)
theorem c1056 : PaidIndex 34 1056 := by
  have sub : c1056bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1056bounds.Sublist Caps127u4.bounds)
  exact c1056tree.paid (domain := p127.wheel) (blocks := c1056bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1056 (by decide +kernel)
def c1057bounds : List (ℕ × ℕ) := [(8760,1353),(8832,1364),(8912,1376),(8984,1389),(9072,1400),(9160,1413),(9272,1428),(9404,1445),(9552,1466),(9736,1489),(9944,1517),(10120,1548),(10144,1550),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10380,1581),(10420,1585),(10480,1596),(10492,1597),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11452,1733),(11608,1755),(11764,1779),(11952,1802),(12196,1831),(12216,1835)]
def c1057tree : CapTree := (.slab .leaf .leaf)
theorem c1057 : PaidIndex 34 1057 := by
  have sub : c1057bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1057bounds.Sublist Caps127u4.bounds)
  exact c1057tree.paid (domain := p127.wheel) (blocks := c1057bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1057 (by decide +kernel)
def c1058bounds : List (ℕ × ℕ) := [(8476,1312),(8600,1328),(8724,1347),(8856,1367),(8980,1388),(9124,1407),(9288,1430),(9464,1455),(9700,1483),(9808,1500),(9900,1511),(9952,1519),(9972,1525),(10056,1536),(10108,1546),(10132,1549),(10232,1561),(10356,1576),(10476,1595),(10628,1614),(10772,1637),(10928,1659),(11088,1682),(11268,1708),(11464,1736),(11700,1766),(11764,1779)]
def c1058tree : CapTree := (.slab .leaf .leaf)
theorem c1058 : PaidIndex 34 1058 := by
  have sub : c1058bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1058bounds.Sublist Caps127u4.bounds)
  exact c1058tree.paid (domain := p127.wheel) (blocks := c1058bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1058 (by decide +kernel)
def c1059bounds : List (ℕ × ℕ) := [(8144,1268),(8232,1280),(8332,1294),(8448,1309),(8592,1327),(8744,1350),(8904,1374),(9064,1399),(9248,1424),(9424,1449),(9452,1453),(9480,1456),(9532,1464),(9600,1472),(9700,1483),(9708,1485),(9740,1490),(9792,1498),(9904,1513),(10000,1530),(10104,1545),(10232,1561),(10380,1581),(10568,1604),(10748,1633),(10932,1660),(11132,1689),(11324,1715)]
def c1059tree : CapTree := (.slab .leaf .leaf)
theorem c1059 : PaidIndex 34 1059 := by
  have sub : c1059bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1059bounds.Sublist Caps127u4.bounds)
  exact c1059tree.paid (domain := p127.wheel) (blocks := c1059bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1059 (by decide +kernel)
def c1060bounds : List (ℕ × ℕ) := [(7880,1227),(7984,1242),(8080,1259),(8192,1274),(8324,1292),(8476,1312),(8656,1336),(8832,1364),(9000,1392),(9072,1400),(9120,1406),(9160,1413),(9216,1419),(9224,1420),(9288,1430),(9352,1440),(9380,1444),(9424,1449),(9520,1461),(9636,1476),(9768,1494),(9920,1514),(10064,1538),(10228,1560),(10420,1585),(10632,1615),(10844,1648),(10904,1657)]
def c1060tree : CapTree := (.slab .leaf .leaf)
theorem c1060 : PaidIndex 34 1060 := by
  have sub : c1060bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1060bounds.Sublist Caps127u4.bounds)
  exact c1060tree.paid (domain := p127.wheel) (blocks := c1060bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1060 (by decide +kernel)
def c1061bounds : List (ℕ × ℕ) := [(7580,1183),(7656,1195),(7728,1207),(7832,1219),(7940,1235),(8040,1251),(8144,1268),(8256,1284),(8400,1302),(8560,1325),(8744,1350),(8792,1356),(8828,1363),(8864,1369),(8904,1374),(8932,1379),(8948,1381),(8976,1387),(9000,1392),(9032,1395),(9036,1396),(9072,1400),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9816,1502),(9960,1521),(10100,1544),(10276,1566),(10460,1593),(10496,1597)]
def c1061tree : CapTree := (.slab .leaf .leaf)
theorem c1061 : PaidIndex 34 1061 := by
  have sub : c1061bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1061bounds.Sublist Caps127u4.bounds)
  exact c1061tree.paid (domain := p127.wheel) (blocks := c1061bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1061 (by decide +kernel)
def c1062bounds : List (ℕ × ℕ) := [(7268,1145),(7320,1151),(7364,1160),(7428,1166),(7516,1177),(7628,1191),(7728,1207),(7860,1224),(7996,1245),(8140,1267),(8300,1289),(8412,1306),(8452,1310),(8492,1315),(8496,1316),(8540,1323),(8612,1330),(8688,1341),(8708,1345),(8760,1353),(8832,1364),(8908,1375),(8976,1387),(9060,1397),(9144,1411),(9248,1424),(9352,1440),(9480,1456),(9636,1476),(9812,1501),(9984,1528),(10104,1545)]
def c1062tree : CapTree := (.slab .leaf .leaf)
theorem c1062 : PaidIndex 34 1062 := by
  have sub : c1062bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1062bounds.Sublist Caps127u4.bounds)
  exact c1062tree.paid (domain := p127.wheel) (blocks := c1062bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1062 (by decide +kernel)
def c1063bounds : List (ℕ × ℕ) := [(7024,1107),(7084,1116),(7148,1126),(7208,1136),(7268,1145),(7336,1155),(7428,1166),(7532,1180),(7668,1197),(7832,1219),(7996,1245),(8104,1262),(8132,1266),(8172,1270),(8176,1271),(8208,1277),(8240,1282),(8272,1287),(8324,1292),(8380,1299),(8384,1300),(8388,1301),(8452,1310),(8528,1320),(8620,1332),(8724,1347),(8828,1363),(8932,1379),(9032,1395),(9144,1411),(9280,1429),(9432,1450),(9608,1474),(9728,1487)]
def c1063tree : CapTree := (.slab .leaf .leaf)
theorem c1063 : PaidIndex 34 1063 := by
  have sub : c1063bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1063bounds.Sublist Caps127u4.bounds)
  exact c1063tree.paid (domain := p127.wheel) (blocks := c1063bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1063 (by decide +kernel)
def c1064bounds : List (ℕ × ℕ) := [(6792,1073),(6876,1084),(6972,1098),(7072,1113),(7168,1129),(7268,1145),(7392,1161),(7532,1180),(7704,1202),(7844,1222),(7896,1229),(7908,1231),(7972,1241),(8040,1251),(8080,1259),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9160,1413),(9336,1438),(9364,1441)]
def c1064tree : CapTree := (.slab .leaf .leaf)
theorem c1064 : PaidIndex 34 1064 := by
  have sub : c1064bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1064bounds.Sublist Caps127u4.bounds)
  exact c1064tree.paid (domain := p127.wheel) (blocks := c1064bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1064 (by decide +kernel)
def c1065bounds : List (ℕ × ℕ) := [(6540,1034),(6584,1044),(6640,1051),(6696,1060),(6772,1069),(6856,1081),(6944,1095),(7036,1109),(7132,1124),(7236,1139),(7340,1156),(7492,1172),(7516,1177),(7532,1180),(7576,1182),(7620,1189),(7660,1196),(7704,1202),(7760,1209),(7784,1214),(7828,1218),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9016,1395)]
def c1065tree : CapTree := (.slab .leaf .leaf)
theorem c1065 : PaidIndex 34 1065 := by
  have sub : c1065bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1065bounds.Sublist Caps127u4.bounds)
  exact c1065tree.paid (domain := p127.wheel) (blocks := c1065bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1065 (by decide +kernel)
def c1066bounds : List (ℕ × ℕ) := [(6396,1013),(6472,1025),(6556,1037),(6640,1051),(6740,1064),(6852,1080),(6972,1098),(7096,1118),(7232,1138),(7360,1159),(7392,1161),(7500,1173),(7504,1175),(7648,1193),(7800,1215),(7968,1240),(8068,1256),(8072,1256),(8184,1272),(8304,1290),(8448,1309),(8616,1331),(8680,1340)]
def c1066tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1066 : PaidIndex 34 1066 := by
  have sub : c1066bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1066bounds.Sublist Caps127u4.bounds)
  exact c1066tree.paid (domain := p127.wheel) (blocks := c1066bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1066 (by decide +kernel)
def c1067bounds : List (ℕ × ℕ) := [(6300,1001),(6368,1010),(6440,1021),(6520,1033),(6604,1046),(6692,1059),(6792,1073),(6904,1089),(7024,1107),(7152,1127),(7236,1139),(7256,1141),(7264,1143),(7268,1145),(7284,1146),(7288,1147),(7308,1149),(7316,1151),(7320,1151),(7332,1154),(7340,1156),(7348,1157),(7360,1159),(7392,1161),(7428,1166),(7488,1171),(7572,1181),(7652,1194),(7728,1207),(7832,1219),(7940,1235),(8040,1251),(8144,1268),(8256,1284),(8400,1302),(8464,1311)]
def c1067tree : CapTree := (.slab .leaf .leaf)
theorem c1067 : PaidIndex 34 1067 := by
  have sub : c1067bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1067bounds.Sublist Caps127u4.bounds)
  exact c1067tree.paid (domain := p127.wheel) (blocks := c1067bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1067 (by decide +kernel)
def c1068bounds : List (ℕ × ℕ) := [(6048,965),(6096,970),(6140,978),(6192,985),(6256,993),(6312,1003),(6384,1012),(6468,1024),(6556,1037),(6644,1052),(6748,1066),(6864,1082),(6984,1101),(7012,1106),(7080,1115),(7108,1120),(7148,1126),(7224,1137),(7228,1137),(7308,1149),(7392,1161),(7512,1176),(7532,1180),(7608,1188),(7656,1195),(7692,1200),(7772,1210),(7780,1213),(7880,1227),(7988,1243),(8080,1259),(8192,1274),(8324,1292),(8356,1298)]
def c1068tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1068 : PaidIndex 34 1068 := by
  have sub : c1068bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1068bounds.Sublist Caps127u4.bounds)
  exact c1068tree.paid (domain := p127.wheel) (blocks := c1068bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1068 (by decide +kernel)
def c1069bounds : List (ℕ × ℕ) := [(5868,937),(5956,948),(6036,962),(6120,975),(6216,988),(6316,1004),(6432,1020),(6560,1039),(6692,1059),(6740,1064),(6780,1070),(6812,1076),(6856,1081),(6864,1082),(6908,1090),(6960,1097),(7008,1105),(7072,1113),(7124,1123),(7188,1131),(7256,1141),(7320,1151),(7392,1161),(7500,1173),(7628,1191),(7776,1211),(7940,1235),(8048,1253)]
def c1069tree : CapTree := (.slab .leaf .leaf)
theorem c1069 : PaidIndex 34 1069 := by
  have sub : c1069bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1069bounds.Sublist Caps127u4.bounds)
  exact c1069tree.paid (domain := p127.wheel) (blocks := c1069bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1069 (by decide +kernel)
def c1070bounds : List (ℕ × ℕ) := [(5640,903),(5708,911),(5764,922),(5824,930),(5896,941),(5992,953),(6060,967),(6144,979),(6256,993),(6380,1011),(6480,1026),(6500,1029),(6516,1031),(6540,1034),(6560,1039),(6576,1042),(6588,1045),(6604,1046),(6628,1049),(6648,1053),(6676,1056),(6696,1060),(6704,1061),(6740,1064),(6780,1070),(6820,1077),(6872,1083),(6928,1092),(6980,1100),(7036,1109),(7096,1118),(7152,1127),(7208,1136),(7268,1145),(7332,1154),(7416,1165),(7516,1177),(7652,1194),(7748,1209)]
def c1070tree : CapTree := (.slab .leaf .leaf)
theorem c1070 : PaidIndex 34 1070 := by
  have sub : c1070bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1070bounds.Sublist Caps127u4.bounds)
  exact c1070tree.paid (domain := p127.wheel) (blocks := c1070bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1070 (by decide +kernel)
def c1071bounds : List (ℕ × ℕ) := [(5432,877),(5488,884),(5556,893),(5644,904),(5752,919),(5860,936),(5996,954),(6128,976),(6268,995),(6276,997),(6312,1003),(6368,1010),(6424,1019),(6448,1022),(6460,1024),(6484,1028),(6556,1037),(6628,1049),(6724,1061),(6812,1076),(6908,1090),(7008,1105),(7112,1121),(7232,1138),(7348,1157),(7456,1167)]
def c1071tree : CapTree := (.slab .leaf .leaf)
theorem c1071 : PaidIndex 34 1071 := by
  have sub : c1071bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1071bounds.Sublist Caps127u4.bounds)
  exact c1071tree.paid (domain := p127.wheel) (blocks := c1071bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1071 (by decide +kernel)
def c1072bounds : List (ℕ × ℕ) := [(5256,848),(5296,857),(5356,864),(5400,874),(5448,880),(5532,889),(5640,903),(5756,920),(5880,938),(6020,959),(6024,960),(6052,966),(6096,970),(6140,978),(6172,982),(6192,985),(6224,990),(6256,993),(6312,1003),(6384,1012),(6468,1024),(6556,1037),(6644,1052),(6748,1066),(6864,1082),(6984,1101),(7108,1120),(7180,1130)]
def c1072tree : CapTree := (.slab .leaf .leaf)
theorem c1072 : PaidIndex 34 1072 := by
  have sub : c1072bounds ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : c1072bounds.Sublist Caps127u4.bounds)
  exact c1072tree.paid (domain := p127.wheel) (blocks := c1072bounds) (fun c h => Caps127u4.sound c (sub h)) 34 1072 (by decide +kernel)
def c1073bounds : List (ℕ × ℕ) := [(5124,821),(5258,840),(5396,862),(5574,884),(5762,913),(5882,930),(5976,944),(5993,947),(6006,948),(6152,968),(6312,991),(6480,1017),(6654,1044),(6846,1072),(6911,1082)]
def c1073tree : CapTree := (.slab .leaf .leaf)
theorem c1073 : PaidIndex 34 1073 := by
  have sub : c1073bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps127u1.bounds)
  exact c1073tree.paid (domain := p127.wheel) (blocks := c1073bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(5042,811),(5142,826),(5268,843),(5402,863),(5592,885),(5768,916),(5773,917),(5796,918),(5910,934),(6026,952),(6182,971),(6346,996),(6518,1022),(6653,1044)]
def c1074tree : CapTree := (.slab .leaf .leaf)
theorem c1074 : PaidIndex 34 1074 := by
  have sub : c1074bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps127u1.bounds)
  exact c1074tree.paid (domain := p127.wheel) (blocks := c1074bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(4924,792),(5026,808),(5136,824),(5266,842),(5420,864),(5616,889),(5670,897),(5702,903),(5762,913),(5880,929),(6006,948),(6152,968),(6316,992),(6482,1018),(6569,1031)]
def c1075tree : CapTree := (.slab .leaf .leaf)
theorem c1075 : PaidIndex 34 1075 := by
  have sub : c1075bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps127u1.bounds)
  exact c1075tree.paid (domain := p127.wheel) (blocks := c1075bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(4740,766),(4838,780),(4956,797),(5082,816),(5234,837),(5396,862),(5432,867),(5544,879),(5562,883),(5670,897),(5796,918),(5948,938),(6102,963),(6286,988),(6405,1004)]
def c1076tree : CapTree := (.slab .leaf .leaf)
theorem c1076 : PaidIndex 34 1076 := by
  have sub : c1076bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps127u1.bounds)
  exact c1076tree.paid (domain := p127.wheel) (blocks := c1076bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(4570,739),(4646,752),(4734,765),(4822,779),(4944,794),(5068,814),(5196,834),(5222,835),(5282,845),(5348,855),(5358,857),(5426,866),(5534,878),(5664,896),(5790,917),(5944,937),(6098,962),(6167,969)]
def c1077tree : CapTree := (.slab .leaf .leaf)
theorem c1077 : PaidIndex 34 1077 := by
  have sub : c1077bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps127u1.bounds)
  exact c1077tree.paid (domain := p127.wheel) (blocks := c1077bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(4412,715),(4496,729),(4620,743),(4720,763),(4838,780),(4960,799),(5026,808),(5082,816),(5118,820),(5142,826),(5161,828),(5222,835),(5296,848),(5370,860),(5468,872),(5612,888),(5756,912),(5912,935),(5937,936)]
def c1078tree : CapTree := (.slab .leaf .leaf)
theorem c1078 : PaidIndex 34 1078 := by
  have sub : c1078bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps127u1.bounds)
  exact c1078tree.paid (domain := p127.wheel) (blocks := c1078bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(4246,690),(4344,704),(4436,720),(4542,735),(4652,753),(4776,771),(4838,780),(4896,788),(4924,792),(4958,798),(4972,801),(5026,808),(5112,819),(5192,833),(5286,846),(5376,861),(5502,876),(5670,897),(5716,904)]
def c1079tree : CapTree := (.slab .leaf .leaf)
theorem c1079 : PaidIndex 34 1079 := by
  have sub : c1079bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps127u1.bounds)
  exact c1079tree.paid (domain := p127.wheel) (blocks := c1079bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1079 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1056, c1056⟩,⟨1057, c1057⟩,⟨1058, c1058⟩,⟨1059, c1059⟩,⟨1060, c1060⟩,⟨1061, c1061⟩,⟨1062, c1062⟩,⟨1063, c1063⟩,⟨1064, c1064⟩,⟨1065, c1065⟩,⟨1066, c1066⟩,⟨1067, c1067⟩,⟨1068, c1068⟩,⟨1069, c1069⟩,⟨1070, c1070⟩,⟨1071, c1071⟩,⟨1072, c1072⟩,⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1080bounds : List (ℕ × ℕ) := [(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5503,877)]
def c1080tree : CapTree := .leaf
theorem c1080 : PaidIndex 34 1080 := by
  have sub : c1080bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps127u1.bounds)
  exact c1080tree.paid (domain := p127.wheel) (blocks := c1080bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(3908,637),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5136,824),(5282,845),(5297,849)]
def c1081tree : CapTree := .leaf
theorem c1081 : PaidIndex 34 1081 := by
  have sub : c1081bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps127u1.bounds)
  exact c1081tree.paid (domain := p127.wheel) (blocks := c1081bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(3750,615),(3780,618),(3796,623),(3812,625),(3840,628),(3878,632),(3916,639),(3960,645),(3995,652),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4208,685),(4254,692),(4330,701),(4396,713),(4452,724),(4512,733),(4620,743),(4714,760),(4806,777),(4924,792),(5042,811),(5100,818)]
def c1082tree : CapTree := .leaf
theorem c1082 : PaidIndex 34 1082 := by
  have sub : c1082bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps127u1.bounds)
  exact c1082tree.paid (domain := p127.wheel) (blocks := c1082bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(3666,603),(3744,614),(3834,627),(3932,642),(4032,659),(4156,676),(4170,679),(4230,687),(4283,695),(4308,697),(4380,710),(4436,720),(4504,731),(4606,742),(4712,759),(4802,776),(4908,791),(4910,792)]
def c1083tree : CapTree := (.slab .leaf .leaf)
theorem c1083 : PaidIndex 34 1083 := by
  have sub : c1083bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps127u1.bounds)
  exact c1083tree.paid (domain := p127.wheel) (blocks := c1083bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(3532,584),(3618,595),(3704,609),(3796,623),(3916,639),(4026,658),(4032,659),(4070,666),(4126,674),(4202,683),(4298,695),(4382,711),(4458,725),(4566,738),(4686,756),(4727,764)]
def c1084tree : CapTree := (.slab .leaf .leaf)
theorem c1084 : PaidIndex 34 1084 := by
  have sub : c1084bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps127u1.bounds)
  exact c1084tree.paid (domain := p127.wheel) (blocks := c1084bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(3400,565),(3458,574),(3532,584),(3630,597),(3736,613),(3872,631),(3894,635),(3966,647),(3974,651),(4032,659),(4104,670),(4176,681),(4254,692),(4356,706),(4442,723),(4551,737)]
def c1085tree : CapTree := (.slab .leaf .leaf)
theorem c1085 : PaidIndex 34 1085 := by
  have sub : c1085bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps127u1.bounds)
  exact c1085tree.paid (domain := p127.wheel) (blocks := c1085bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1085 (by decide +kernel)
def c1086bounds : List (ℕ × ℕ) := [(3290,548),(3354,559),(3438,570),(3532,584),(3648,600),(3752,616),(3786,620),(3820,626),(3829,627),(3912,638),(3995,652),(4074,667),(4172,680),(4308,697),(4381,711)]
def c1086tree : CapTree := (.slab .leaf .leaf)
theorem c1086 : PaidIndex 34 1086 := by
  have sub : c1086bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps127u1.bounds)
  exact c1086tree.paid (domain := p127.wheel) (blocks := c1086bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(3158,528),(3212,536),(3278,545),(3347,556),(3422,568),(3518,581),(3586,593),(3630,597),(3638,599),(3684,607),(3689,608),(3750,615),(3820,626),(3912,638),(3995,652),(4074,667),(4172,680),(4218,686)]
def c1087tree : CapTree := (.slab .leaf .leaf)
theorem c1087 : PaidIndex 34 1087 := by
  have sub : c1087bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps127u1.bounds)
  exact c1087tree.paid (domain := p127.wheel) (blocks := c1087bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(3108,516),(3158,528),(3216,537),(3288,547),(3354,559),(3438,570),(3512,579),(3542,585),(3552,587),(3553,588),(3612,594),(3668,604),(3736,613),(3812,625),(3908,637),(3995,652),(4061,665)]
def c1088tree : CapTree := (.slab .leaf .leaf)
theorem c1088 : PaidIndex 34 1088 := by
  have sub : c1088bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps127u1.bounds)
  exact c1088tree.paid (domain := p127.wheel) (blocks := c1088bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(3066,510),(3136,522),(3204,534),(3278,545),(3348,558),(3438,570),(3456,573),(3466,576),(3510,578),(3552,587),(3612,594),(3668,604),(3744,614),(3820,626),(3916,639),(3959,645)]
def c1089tree : CapTree := (.slab .leaf .leaf)
theorem c1089 : PaidIndex 34 1089 := by
  have sub : c1089bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps127u1.bounds)
  exact c1089tree.paid (domain := p127.wheel) (blocks := c1089bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(2906,485),(2928,488),(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3910,638)]
def c1090tree : CapTree := .leaf
theorem c1090 : PaidIndex 34 1090 := by
  have sub : c1090bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps127u1.bounds)
  exact c1090tree.paid (domain := p127.wheel) (blocks := c1090bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1090 (by decide +kernel)
def c1091bounds : List (ℕ × ℕ) := [(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3764,617)]
def c1091tree : CapTree := .leaf
theorem c1091 : PaidIndex 34 1091 := by
  have sub : c1091bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps127u1.bounds)
  exact c1091tree.paid (domain := p127.wheel) (blocks := c1091bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(2740,462),(2802,471),(2880,482),(2972,495),(3072,511),(3110,517),(3152,526),(3158,528),(3177,531),(3186,533),(3236,539),(3288,547),(3347,556),(3410,566),(3504,577),(3586,593),(3624,597)]
def c1092tree : CapTree := (.slab .leaf .leaf)
theorem c1092 : PaidIndex 34 1092 := by
  have sub : c1092bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps127u1.bounds)
  exact c1092tree.paid (domain := p127.wheel) (blocks := c1092bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3489,576)]
def c1093tree : CapTree := .leaf
theorem c1093 : PaidIndex 34 1093 := by
  have sub : c1093bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps127u1.bounds)
  exact c1093tree.paid (domain := p127.wheel) (blocks := c1093bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3359,560)]
def c1094tree : CapTree := .leaf
theorem c1094 : PaidIndex 34 1094 := by
  have sub : c1094bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps127u1.bounds)
  exact c1094tree.paid (domain := p127.wheel) (blocks := c1094bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1094 (by decide +kernel)
def c1095bounds : List (ℕ × ℕ) := [(2440,411),(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3233,539)]
def c1095tree : CapTree := .leaf
theorem c1095 : PaidIndex 34 1095 := by
  have sub : c1095bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps127u1.bounds)
  exact c1095tree.paid (domain := p127.wheel) (blocks := c1095bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(2390,406),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3113,518)]
def c1096tree : CapTree := .leaf
theorem c1096 : PaidIndex 34 1096 := by
  have sub : c1096bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps127u1.bounds)
  exact c1096tree.paid (domain := p127.wheel) (blocks := c1096bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1096 (by decide +kernel)
def c1097bounds : List (ℕ × ℕ) := [(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3074,512)]
def c1097tree : CapTree := .leaf
theorem c1097 : PaidIndex 34 1097 := by
  have sub : c1097bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps127u1.bounds)
  exact c1097tree.paid (domain := p127.wheel) (blocks := c1097bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2582,436),(2618,444),(2670,451),(2722,460),(2792,469),(2874,481),(2972,495),(2997,501)]
def c1098tree : CapTree := .leaf
theorem c1098 : PaidIndex 34 1098 := by
  have sub : c1098bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps127u1.bounds)
  exact c1098tree.paid (domain := p127.wheel) (blocks := c1098bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(2194,377),(2252,384),(2322,394),(2406,407),(2483,420),(2506,427),(2536,431),(2539,432),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2885,484)]
def c1099tree : CapTree := (.slab .leaf .leaf)
theorem c1099 : PaidIndex 34 1099 := by
  have sub : c1099bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps127u1.bounds)
  exact c1099tree.paid (domain := p127.wheel) (blocks := c1099bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(2126,366),(2178,374),(2252,384),(2336,397),(2410,408),(2444,412),(2446,413),(2466,417),(2506,427),(2562,434),(2618,444),(2680,453),(2750,464),(2778,468)]
def c1100tree : CapTree := (.slab .leaf .leaf)
theorem c1100 : PaidIndex 34 1100 := by
  have sub : c1100bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps127u1.bounds)
  exact c1100tree.paid (domain := p127.wheel) (blocks := c1100bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(2034,354),(2076,360),(2132,367),(2194,377),(2284,388),(2326,395),(2357,400),(2386,405),(2456,415),(2506,427),(2582,436),(2646,449),(2674,452)]
def c1101tree : CapTree := (.slab .leaf .leaf)
theorem c1101 : PaidIndex 34 1101 := by
  have sub : c1101bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps127u1.bounds)
  exact c1101tree.paid (domain := p127.wheel) (blocks := c1101bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(1944,338),(1958,340),(1970,343),(1988,345),(2000,348),(2010,350),(2020,352),(2024,353),(2034,354),(2050,356),(2072,359),(2100,362),(2132,367),(2172,373),(2220,380),(2284,388),(2360,400),(2450,413),(2528,429),(2575,436)]
def c1102tree : CapTree := .leaf
theorem c1102 : PaidIndex 34 1102 := by
  have sub : c1102bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps127u1.bounds)
  exact c1102tree.paid (domain := p127.wheel) (blocks := c1102bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(1896,331),(1944,338),(1992,346),(2036,355),(2102,363),(2148,369),(2178,374),(2187,376),(2190,376),(2252,384),(2322,394),(2406,407),(2479,419)]
def c1103tree : CapTree := (.slab .leaf .leaf)
theorem c1103 : PaidIndex 34 1103 := by
  have sub : c1103bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps127u1.bounds)
  exact c1103tree.paid (domain := p127.wheel) (blocks := c1103bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1103 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩,⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩,⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩,⟨1095, c1095⟩,⟨1096, c1096⟩,⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1104bounds : List (ℕ × ℕ) := [(1824,319),(1866,325),(1898,332),(1944,338),(1992,346),(2036,355),(2060,357),(2086,361),(2102,363),(2107,364),(2120,365),(2160,371),(2198,378),(2256,385),(2326,395),(2386,405)]
def c1104tree : CapTree := (.slab .leaf .leaf)
theorem c1104 : PaidIndex 34 1104 := by
  have sub : c1104bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps127u1.bounds)
  exact c1104tree.paid (domain := p127.wheel) (blocks := c1104bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(1770,309),(1812,316),(1854,324),(1896,331),(1956,339),(1970,343),(1992,346),(2004,349),(2010,350),(2024,353),(2030,354),(2036,355),(2060,357),(2100,362),(2148,369),(2194,377),(2256,385),(2297,391)]
def c1105tree : CapTree := (.slab .leaf .leaf)
theorem c1105 : PaidIndex 34 1105 := by
  have sub : c1105bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps127u1.bounds)
  exact c1105tree.paid (domain := p127.wheel) (blocks := c1105bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(1700,298),(1742,304),(1782,312),(1824,319),(1872,326),(1896,331),(1902,333),(1932,335),(1955,339),(1958,340),(1982,344),(2004,349),(2024,353),(2050,356),(2086,361),(2132,367),(2186,375),(2212,380)]
def c1106tree : CapTree := (.slab .leaf .leaf)
theorem c1106 : PaidIndex 34 1106 := by
  have sub : c1106bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps127u1.bounds)
  exact c1106tree.paid (domain := p127.wheel) (blocks := c1106bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(1636,288),(1682,294),(1730,302),(1776,311),(1824,319),(1828,320),(1850,323),(1876,327),(1882,328),(1884,329),(1896,331),(1932,335),(1962,341),(1992,346),(2020,352),(2060,357),(2116,364),(2129,367)]
def c1107tree : CapTree := (.slab .leaf .leaf)
theorem c1107 : PaidIndex 34 1107 := by
  have sub : c1107bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps127u1.bounds)
  exact c1107tree.paid (domain := p127.wheel) (blocks := c1107bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(1572,279),(1602,283),(1636,288),(1682,294),(1734,303),(1770,309),(1782,312),(1784,313),(1812,316),(1815,317),(1830,321),(1854,324),(1882,328),(1902,333),(1940,337),(1970,343),(2004,349),(2036,355),(2050,356)]
def c1108tree : CapTree := (.slab .leaf .leaf)
theorem c1108 : PaidIndex 34 1108 := by
  have sub : c1108bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps127u1.bounds)
  exact c1108tree.paid (domain := p127.wheel) (blocks := c1108bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(1535,267),(1566,277),(1590,282),(1630,287),(1682,294),(1706,299),(1734,303),(1748,305),(1764,308),(1784,313),(1812,316),(1830,321),(1866,325),(1896,331),(1936,336),(1970,343),(1974,344)]
def c1109tree : CapTree := (.slab .leaf .leaf)
theorem c1109 : PaidIndex 34 1109 := by
  have sub : c1109bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps127u1.bounds)
  exact c1109tree.paid (domain := p127.wheel) (blocks := c1109bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1109 (by decide +kernel)
def c1110bounds : List (ℕ × ℕ) := [(1490,260),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1812,316),(1854,324),(1896,331),(1900,333)]
def c1110tree : CapTree := .leaf
theorem c1110 : PaidIndex 34 1110 := by
  have sub : c1110bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps127u1.bounds)
  exact c1110tree.paid (domain := p127.wheel) (blocks := c1110bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(1476,257),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1853,324)]
def c1111tree : CapTree := .leaf
theorem c1111 : PaidIndex 34 1111 := by
  have sub : c1111bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps127u1.bounds)
  exact c1111tree.paid (domain := p127.wheel) (blocks := c1111bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1829,321)]
def c1112tree : CapTree := .leaf
theorem c1112 : PaidIndex 34 1112 := by
  have sub : c1112bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps127u1.bounds)
  exact c1112tree.paid (domain := p127.wheel) (blocks := c1112bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(1370,240),(1410,246),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1761,308)]
def c1113tree : CapTree := .leaf
theorem c1113 : PaidIndex 34 1113 := by
  have sub : c1113bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps127u1.bounds)
  exact c1113tree.paid (domain := p127.wheel) (blocks := c1113bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(1322,231),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1696,297)]
def c1114tree : CapTree := .leaf
theorem c1114 : PaidIndex 34 1114 := by
  have sub : c1114bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps127u1.bounds)
  exact c1114tree.paid (domain := p127.wheel) (blocks := c1114bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1114 (by decide +kernel)
def c1115bounds : List (ℕ × ℕ) := [(1268,223),(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1562,276),(1580,280),(1606,284),(1632,288)]
def c1115tree : CapTree := .leaf
theorem c1115 : PaidIndex 34 1115 := by
  have sub : c1115bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps127u1.bounds)
  exact c1115tree.paid (domain := p127.wheel) (blocks := c1115bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(1220,215),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1572,279)]
def c1116tree : CapTree := .leaf
theorem c1116 : PaidIndex 34 1116 := by
  have sub : c1116bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps127u1.bounds)
  exact c1116tree.paid (domain := p127.wheel) (blocks := c1116bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(1186,208),(1218,214),(1248,219),(1284,225),(1322,231),(1362,237),(1404,245),(1456,253),(1500,262),(1513,265)]
def c1117tree : CapTree := .leaf
theorem c1117 : PaidIndex 34 1117 := by
  have sub : c1117bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps127u1.bounds)
  exact c1117tree.paid (domain := p127.wheel) (blocks := c1117bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(1164,205),(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1456,253),(1457,255)]
def c1118tree : CapTree := .leaf
theorem c1118 : PaidIndex 34 1118 := by
  have sub : c1118bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps127u1.bounds)
  exact c1118tree.paid (domain := p127.wheel) (blocks := c1118bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1118 (by decide +kernel)
def c1119bounds : List (ℕ × ℕ) := [(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1438,251)]
def c1119tree : CapTree := .leaf
theorem c1119 : PaidIndex 34 1119 := by
  have sub : c1119bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps127u1.bounds)
  exact c1119tree.paid (domain := p127.wheel) (blocks := c1119bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1402,245)]
def c1120tree : CapTree := .leaf
theorem c1120 : PaidIndex 34 1120 := by
  have sub : c1120bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps127u1.bounds)
  exact c1120tree.paid (domain := p127.wheel) (blocks := c1120bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1120 (by decide +kernel)
def c1121bounds : List (ℕ × ℕ) := [(1050,187),(1070,190),(1098,194),(1124,199),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1350,236)]
def c1121tree : CapTree := .leaf
theorem c1121 : PaidIndex 34 1121 := by
  have sub : c1121bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps127u1.bounds)
  exact c1121tree.paid (domain := p127.wheel) (blocks := c1121bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1300,227)]
def c1122tree : CapTree := .leaf
theorem c1122 : PaidIndex 34 1122 := by
  have sub : c1122bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps127u1.bounds)
  exact c1122tree.paid (domain := p127.wheel) (blocks := c1122bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(980,175),(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1251,220)]
def c1123tree : CapTree := .leaf
theorem c1123 : PaidIndex 34 1123 := by
  have sub : c1123bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps127u1.bounds)
  exact c1123tree.paid (domain := p127.wheel) (blocks := c1123bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(942,169),(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1205,213)]
def c1124tree : CapTree := .leaf
theorem c1124 : PaidIndex 34 1124 := by
  have sub : c1124bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps127u1.bounds)
  exact c1124tree.paid (domain := p127.wheel) (blocks := c1124bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(902,163),(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1160,205)]
def c1125tree : CapTree := .leaf
theorem c1125 : PaidIndex 34 1125 := by
  have sub : c1125bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps127u1.bounds)
  exact c1125tree.paid (domain := p127.wheel) (blocks := c1125bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1117,198)]
def c1126tree : CapTree := .leaf
theorem c1126 : PaidIndex 34 1126 := by
  have sub : c1126bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps127u1.bounds)
  exact c1126tree.paid (domain := p127.wheel) (blocks := c1126bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(842,153),(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(994,177),(1022,183),(1056,188),(1075,191)]
def c1127tree : CapTree := .leaf
theorem c1127 : PaidIndex 34 1127 := by
  have sub : c1127bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps127u1.bounds)
  exact c1127tree.paid (domain := p127.wheel) (blocks := c1127bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1127 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩,⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩,⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩,⟨1119, c1119⟩,⟨1120, c1120⟩,⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1128bounds : List (ℕ × ℕ) := [(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1035,185)]
def c1128tree : CapTree := .leaf
theorem c1128 : PaidIndex 34 1128 := by
  have sub : c1128bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps127u1.bounds)
  exact c1128tree.paid (domain := p127.wheel) (blocks := c1128bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(996,178)]
def c1129tree : CapTree := .leaf
theorem c1129 : PaidIndex 34 1129 := by
  have sub : c1129bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps127u1.bounds)
  exact c1129tree.paid (domain := p127.wheel) (blocks := c1129bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(959,171)]
def c1130tree : CapTree := .leaf
theorem c1130 : PaidIndex 34 1130 := by
  have sub : c1130bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps127u1.bounds)
  exact c1130tree.paid (domain := p127.wheel) (blocks := c1130bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(924,166)]
def c1131tree : CapTree := .leaf
theorem c1131 : PaidIndex 34 1131 := by
  have sub : c1131bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps127u1.bounds)
  exact c1131tree.paid (domain := p127.wheel) (blocks := c1131bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(889,161)]
def c1132tree : CapTree := .leaf
theorem c1132 : PaidIndex 34 1132 := by
  have sub : c1132bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps127u1.bounds)
  exact c1132tree.paid (domain := p127.wheel) (blocks := c1132bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(838,152),(860,156),(867,158)]
def c1133tree : CapTree := .leaf
theorem c1133 : PaidIndex 34 1133 := by
  have sub : c1133bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps127u1.bounds)
  exact c1133tree.paid (domain := p127.wheel) (blocks := c1133bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1133 (by decide +kernel)
def c1134bounds : List (ℕ × ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(856,156)]
def c1134tree : CapTree := .leaf
theorem c1134 : PaidIndex 34 1134 := by
  have sub : c1134bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps127u1.bounds)
  exact c1134tree.paid (domain := p127.wheel) (blocks := c1134bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(824,151)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 34 1135 := by
  have sub : c1135bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps127u1.bounds)
  exact c1135tree.paid (domain := p127.wheel) (blocks := c1135bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(794,145)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 34 1136 := by
  have sub : c1136bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps127u1.bounds)
  exact c1136tree.paid (domain := p127.wheel) (blocks := c1136bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(764,140)]
def c1137tree : CapTree := .leaf
theorem c1137 : PaidIndex 34 1137 := by
  have sub : c1137bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps127u1.bounds)
  exact c1137tree.paid (domain := p127.wheel) (blocks := c1137bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(648,119),(660,122),(672,124),(686,127),(702,129),(720,132),(735,135)]
def c1138tree : CapTree := .leaf
theorem c1138 : PaidIndex 34 1138 := by
  have sub : c1138bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps127u1.bounds)
  exact c1138tree.paid (domain := p127.wheel) (blocks := c1138bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1138 (by decide +kernel)
def c1139bounds : List (ℕ × ℕ) := [(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(708,130)]
def c1139tree : CapTree := .leaf
theorem c1139 : PaidIndex 34 1139 := by
  have sub : c1139bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps127u1.bounds)
  exact c1139tree.paid (domain := p127.wheel) (blocks := c1139bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(682,127)]
def c1140tree : CapTree := .leaf
theorem c1140 : PaidIndex 34 1140 := by
  have sub : c1140bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps127u1.bounds)
  exact c1140tree.paid (domain := p127.wheel) (blocks := c1140bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(673,125)]
def c1141tree : CapTree := .leaf
theorem c1141 : PaidIndex 34 1141 := by
  have sub : c1141bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps127u1.bounds)
  exact c1141tree.paid (domain := p127.wheel) (blocks := c1141bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(656,121)]
def c1142tree : CapTree := .leaf
theorem c1142 : PaidIndex 34 1142 := by
  have sub : c1142bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps127u1.bounds)
  exact c1142tree.paid (domain := p127.wheel) (blocks := c1142bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1142 (by decide +kernel)
def c1143bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(632,117)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 34 1143 := by
  have sub : c1143bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps127u1.bounds)
  exact c1143tree.paid (domain := p127.wheel) (blocks := c1143bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(608,113)]
def c1144tree : CapTree := .leaf
theorem c1144 : PaidIndex 34 1144 := by
  have sub : c1144bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps127u1.bounds)
  exact c1144tree.paid (domain := p127.wheel) (blocks := c1144bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1144 (by decide +kernel)
def c1145bounds : List (ℕ × ℕ) := [(462,88),(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(586,109)]
def c1145tree : CapTree := .leaf
theorem c1145 : PaidIndex 34 1145 := by
  have sub : c1145bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps127u1.bounds)
  exact c1145tree.paid (domain := p127.wheel) (blocks := c1145bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(564,106)]
def c1146tree : CapTree := .leaf
theorem c1146 : PaidIndex 34 1146 := by
  have sub : c1146bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps127u1.bounds)
  exact c1146tree.paid (domain := p127.wheel) (blocks := c1146bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(543,102)]
def c1147tree : CapTree := .leaf
theorem c1147 : PaidIndex 34 1147 := by
  have sub : c1147bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps127u1.bounds)
  exact c1147tree.paid (domain := p127.wheel) (blocks := c1147bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(523,99)]
def c1148tree : CapTree := .leaf
theorem c1148 : PaidIndex 34 1148 := by
  have sub : c1148bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps127u1.bounds)
  exact c1148tree.paid (domain := p127.wheel) (blocks := c1148bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(503,94)]
def c1149tree : CapTree := .leaf
theorem c1149 : PaidIndex 34 1149 := by
  have sub : c1149bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps127u1.bounds)
  exact c1149tree.paid (domain := p127.wheel) (blocks := c1149bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(484,93)]
def c1150tree : CapTree := .leaf
theorem c1150 : PaidIndex 34 1150 := by
  have sub : c1150bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps127u1.bounds)
  exact c1150tree.paid (domain := p127.wheel) (blocks := c1150bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(466,89)]
def c1151tree : CapTree := .leaf
theorem c1151 : PaidIndex 34 1151 := by
  have sub : c1151bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps127u1.bounds)
  exact c1151tree.paid (domain := p127.wheel) (blocks := c1151bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1151 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩,⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩,⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩,⟨1143, c1143⟩,⟨1144, c1144⟩,⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1152bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(449,86)]
def c1152tree : CapTree := .leaf
theorem c1152 : PaidIndex 34 1152 := by
  have sub : c1152bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps127u1.bounds)
  exact c1152tree.paid (domain := p127.wheel) (blocks := c1152bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1152 (by decide +kernel)
def c1153bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
def c1153tree : CapTree := .leaf
theorem c1153 : PaidIndex 34 1153 := by
  have sub : c1153bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1153bounds.Sublist Caps127u1.bounds)
  exact c1153tree.paid (domain := p127.wheel) (blocks := c1153bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1153 (by decide +kernel)
def c1154bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(416,79)]
def c1154tree : CapTree := .leaf
theorem c1154 : PaidIndex 34 1154 := by
  have sub : c1154bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1154bounds.Sublist Caps127u1.bounds)
  exact c1154tree.paid (domain := p127.wheel) (blocks := c1154bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1154 (by decide +kernel)
def c1155bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(406,78)]
def c1155tree : CapTree := .leaf
theorem c1155 : PaidIndex 34 1155 := by
  have sub : c1155bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1155bounds.Sublist Caps127u1.bounds)
  exact c1155tree.paid (domain := p127.wheel) (blocks := c1155bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1155 (by decide +kernel)
def c1156bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(401,78)]
def c1156tree : CapTree := .leaf
theorem c1156 : PaidIndex 34 1156 := by
  have sub : c1156bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1156bounds.Sublist Caps127u1.bounds)
  exact c1156tree.paid (domain := p127.wheel) (blocks := c1156bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1156 (by decide +kernel)
def c1157bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(386,74)]
def c1157tree : CapTree := .leaf
theorem c1157 : PaidIndex 34 1157 := by
  have sub : c1157bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1157bounds.Sublist Caps127u1.bounds)
  exact c1157tree.paid (domain := p127.wheel) (blocks := c1157bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1157 (by decide +kernel)
def c1158bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(371,71)]
def c1158tree : CapTree := .leaf
theorem c1158 : PaidIndex 34 1158 := by
  have sub : c1158bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1158bounds.Sublist Caps127u1.bounds)
  exact c1158tree.paid (domain := p127.wheel) (blocks := c1158bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1158 (by decide +kernel)
def c1159bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(358,69)]
def c1159tree : CapTree := .leaf
theorem c1159 : PaidIndex 34 1159 := by
  have sub : c1159bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1159bounds.Sublist Caps127u1.bounds)
  exact c1159tree.paid (domain := p127.wheel) (blocks := c1159bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1159 (by decide +kernel)
def c1160bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(344,66)]
def c1160tree : CapTree := .leaf
theorem c1160 : PaidIndex 34 1160 := by
  have sub : c1160bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1160bounds.Sublist Caps127u1.bounds)
  exact c1160tree.paid (domain := p127.wheel) (blocks := c1160bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1160 (by decide +kernel)
def c1161bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(332,65)]
def c1161tree : CapTree := .leaf
theorem c1161 : PaidIndex 34 1161 := by
  have sub : c1161bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1161bounds.Sublist Caps127u1.bounds)
  exact c1161tree.paid (domain := p127.wheel) (blocks := c1161bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1161 (by decide +kernel)
def c1162bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(319,63)]
def c1162tree : CapTree := .leaf
theorem c1162 : PaidIndex 34 1162 := by
  have sub : c1162bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1162bounds.Sublist Caps127u1.bounds)
  exact c1162tree.paid (domain := p127.wheel) (blocks := c1162bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1162 (by decide +kernel)
def c1163bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(315,62)]
def c1163tree : CapTree := .leaf
theorem c1163 : PaidIndex 34 1163 := by
  have sub : c1163bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1163bounds.Sublist Caps127u1.bounds)
  exact c1163tree.paid (domain := p127.wheel) (blocks := c1163bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1163 (by decide +kernel)
def c1164bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(307,61)]
def c1164tree : CapTree := .leaf
theorem c1164 : PaidIndex 34 1164 := by
  have sub : c1164bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1164bounds.Sublist Caps127u1.bounds)
  exact c1164tree.paid (domain := p127.wheel) (blocks := c1164bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1164 (by decide +kernel)
def c1165bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(296,58)]
def c1165tree : CapTree := .leaf
theorem c1165 : PaidIndex 34 1165 := by
  have sub : c1165bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1165bounds.Sublist Caps127u1.bounds)
  exact c1165tree.paid (domain := p127.wheel) (blocks := c1165bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1165 (by decide +kernel)
def c1166bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(285,57)]
def c1166tree : CapTree := .leaf
theorem c1166 : PaidIndex 34 1166 := by
  have sub : c1166bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1166bounds.Sublist Caps127u1.bounds)
  exact c1166tree.paid (domain := p127.wheel) (blocks := c1166bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1166 (by decide +kernel)
def c1167bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(260,52),(272,55),(274,56)]
def c1167tree : CapTree := .leaf
theorem c1167 : PaidIndex 34 1167 := by
  have sub : c1167bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1167bounds.Sublist Caps127u1.bounds)
  exact c1167tree.paid (domain := p127.wheel) (blocks := c1167bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1167 (by decide +kernel)
def c1168bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(264,53)]
def c1168tree : CapTree := .leaf
theorem c1168 : PaidIndex 34 1168 := by
  have sub : c1168bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1168bounds.Sublist Caps127u1.bounds)
  exact c1168tree.paid (domain := p127.wheel) (blocks := c1168bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1168 (by decide +kernel)
def c1169bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(254,52)]
def c1169tree : CapTree := .leaf
theorem c1169 : PaidIndex 34 1169 := by
  have sub : c1169bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1169bounds.Sublist Caps127u1.bounds)
  exact c1169tree.paid (domain := p127.wheel) (blocks := c1169bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1169 (by decide +kernel)
def c1170bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(245,50)]
def c1170tree : CapTree := .leaf
theorem c1170 : PaidIndex 34 1170 := by
  have sub : c1170bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1170bounds.Sublist Caps127u1.bounds)
  exact c1170tree.paid (domain := p127.wheel) (blocks := c1170bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1170 (by decide +kernel)
def c1171bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(236,48)]
def c1171tree : CapTree := .leaf
theorem c1171 : PaidIndex 34 1171 := by
  have sub : c1171bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1171bounds.Sublist Caps127u1.bounds)
  exact c1171tree.paid (domain := p127.wheel) (blocks := c1171bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1171 (by decide +kernel)
def c1172bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(227,47)]
def c1172tree : CapTree := .leaf
theorem c1172 : PaidIndex 34 1172 := by
  have sub : c1172bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1172bounds.Sublist Caps127u1.bounds)
  exact c1172tree.paid (domain := p127.wheel) (blocks := c1172bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1172 (by decide +kernel)
def c1173bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46)]
def c1173tree : CapTree := .leaf
theorem c1173 : PaidIndex 34 1173 := by
  have sub : c1173bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1173bounds.Sublist Caps127u1.bounds)
  exact c1173tree.paid (domain := p127.wheel) (blocks := c1173bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1173 (by decide +kernel)
def c1174bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43)]
def c1174tree : CapTree := .leaf
theorem c1174 : PaidIndex 34 1174 := by
  have sub : c1174bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1174bounds.Sublist Caps127u1.bounds)
  exact c1174tree.paid (domain := p127.wheel) (blocks := c1174bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1174 (by decide +kernel)
def c1175bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(203,43)]
def c1175tree : CapTree := .leaf
theorem c1175 : PaidIndex 34 1175 := by
  have sub : c1175bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1175bounds.Sublist Caps127u1.bounds)
  exact c1175tree.paid (domain := p127.wheel) (blocks := c1175bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1175 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1152, c1152⟩,⟨1153, c1153⟩,⟨1154, c1154⟩,⟨1155, c1155⟩,⟨1156, c1156⟩,⟨1157, c1157⟩,⟨1158, c1158⟩,⟨1159, c1159⟩,⟨1160, c1160⟩,⟨1161, c1161⟩,⟨1162, c1162⟩,⟨1163, c1163⟩,⟨1164, c1164⟩,⟨1165, c1165⟩,⟨1166, c1166⟩,⟨1167, c1167⟩,⟨1168, c1168⟩,⟨1169, c1169⟩,⟨1170, c1170⟩,⟨1171, c1171⟩,⟨1172, c1172⟩,⟨1173, c1173⟩,⟨1174, c1174⟩,⟨1175, c1175⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow34Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1176bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(195,41)]
def c1176tree : CapTree := .leaf
theorem c1176 : PaidIndex 34 1176 := by
  have sub : c1176bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1176bounds.Sublist Caps127u1.bounds)
  exact c1176tree.paid (domain := p127.wheel) (blocks := c1176bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1176 (by decide +kernel)
def c1177bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(190,41)]
def c1177tree : CapTree := .leaf
theorem c1177 : PaidIndex 34 1177 := by
  have sub : c1177bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1177bounds.Sublist Caps127u1.bounds)
  exact c1177tree.paid (domain := p127.wheel) (blocks := c1177bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1177 (by decide +kernel)
def c1178bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(188,40)]
def c1178tree : CapTree := .leaf
theorem c1178 : PaidIndex 34 1178 := by
  have sub : c1178bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1178bounds.Sublist Caps127u1.bounds)
  exact c1178tree.paid (domain := p127.wheel) (blocks := c1178bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1178 (by decide +kernel)
def c1179bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(181,38)]
def c1179tree : CapTree := .leaf
theorem c1179 : PaidIndex 34 1179 := by
  have sub : c1179bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1179bounds.Sublist Caps127u1.bounds)
  exact c1179tree.paid (domain := p127.wheel) (blocks := c1179bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1179 (by decide +kernel)
def c1180bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(174,37)]
def c1180tree : CapTree := .leaf
theorem c1180 : PaidIndex 34 1180 := by
  have sub : c1180bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1180bounds.Sublist Caps127u1.bounds)
  exact c1180tree.paid (domain := p127.wheel) (blocks := c1180bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1180 (by decide +kernel)
def c1181bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36)]
def c1181tree : CapTree := .leaf
theorem c1181 : PaidIndex 34 1181 := by
  have sub : c1181bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1181bounds.Sublist Caps127u1.bounds)
  exact c1181tree.paid (domain := p127.wheel) (blocks := c1181bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1181 (by decide +kernel)
def c1182bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(161,35)]
def c1182tree : CapTree := .leaf
theorem c1182 : PaidIndex 34 1182 := by
  have sub : c1182bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1182bounds.Sublist Caps127u1.bounds)
  exact c1182tree.paid (domain := p127.wheel) (blocks := c1182bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1182 (by decide +kernel)
def c1183bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(155,33)]
def c1183tree : CapTree := .leaf
theorem c1183 : PaidIndex 34 1183 := by
  have sub : c1183bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1183bounds.Sublist Caps127u1.bounds)
  exact c1183tree.paid (domain := p127.wheel) (blocks := c1183bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1183 (by decide +kernel)
def c1184bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(150,32)]
def c1184tree : CapTree := .leaf
theorem c1184 : PaidIndex 34 1184 := by
  have sub : c1184bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1184bounds.Sublist Caps127u1.bounds)
  exact c1184tree.paid (domain := p127.wheel) (blocks := c1184bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1184 (by decide +kernel)
def c1185bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(148,32)]
def c1185tree : CapTree := .leaf
theorem c1185 : PaidIndex 34 1185 := by
  have sub : c1185bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1185bounds.Sublist Caps127u1.bounds)
  exact c1185tree.paid (domain := p127.wheel) (blocks := c1185bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1185 (by decide +kernel)
def c1186bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(144,31)]
def c1186tree : CapTree := .leaf
theorem c1186 : PaidIndex 34 1186 := by
  have sub : c1186bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1186bounds.Sublist Caps127u1.bounds)
  exact c1186tree.paid (domain := p127.wheel) (blocks := c1186bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1186 (by decide +kernel)
def c1187bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(139,30)]
def c1187tree : CapTree := .leaf
theorem c1187 : PaidIndex 34 1187 := by
  have sub : c1187bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1187bounds.Sublist Caps127u1.bounds)
  exact c1187tree.paid (domain := p127.wheel) (blocks := c1187bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1187 (by decide +kernel)
def c1188bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(134,29)]
def c1188tree : CapTree := .leaf
theorem c1188 : PaidIndex 34 1188 := by
  have sub : c1188bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1188bounds.Sublist Caps127u1.bounds)
  exact c1188tree.paid (domain := p127.wheel) (blocks := c1188bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1188 (by decide +kernel)
def c1189bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(129,28)]
def c1189tree : CapTree := .leaf
theorem c1189 : PaidIndex 34 1189 := by
  have sub : c1189bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1189bounds.Sublist Caps127u1.bounds)
  exact c1189tree.paid (domain := p127.wheel) (blocks := c1189bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1189 (by decide +kernel)
def c1190bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(124,27)]
def c1190tree : CapTree := .leaf
theorem c1190 : PaidIndex 34 1190 := by
  have sub : c1190bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1190bounds.Sublist Caps127u1.bounds)
  exact c1190tree.paid (domain := p127.wheel) (blocks := c1190bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1190 (by decide +kernel)
def c1191bounds : List (ℕ × ℕ) := [(100,23),(110,24),(119,26)]
def c1191tree : CapTree := .leaf
theorem c1191 : PaidIndex 34 1191 := by
  have sub : c1191bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1191bounds.Sublist Caps127u1.bounds)
  exact c1191tree.paid (domain := p127.wheel) (blocks := c1191bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1191 (by decide +kernel)
def c1192bounds : List (ℕ × ℕ) := [(100,23),(110,24),(115,26)]
def c1192tree : CapTree := .leaf
theorem c1192 : PaidIndex 34 1192 := by
  have sub : c1192bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1192bounds.Sublist Caps127u1.bounds)
  exact c1192tree.paid (domain := p127.wheel) (blocks := c1192bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1192 (by decide +kernel)
def c1193bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(111,25)]
def c1193tree : CapTree := .leaf
theorem c1193 : PaidIndex 34 1193 := by
  have sub : c1193bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1193bounds.Sublist Caps127u1.bounds)
  exact c1193tree.paid (domain := p127.wheel) (blocks := c1193bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1193 (by decide +kernel)
def c1194bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(106,24)]
def c1194tree : CapTree := .leaf
theorem c1194 : PaidIndex 34 1194 := by
  have sub : c1194bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1194bounds.Sublist Caps127u1.bounds)
  exact c1194tree.paid (domain := p127.wheel) (blocks := c1194bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1194 (by decide +kernel)
def c1195bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(102,24)]
def c1195tree : CapTree := .leaf
theorem c1195 : PaidIndex 34 1195 := by
  have sub : c1195bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1195bounds.Sublist Caps127u1.bounds)
  exact c1195tree.paid (domain := p127.wheel) (blocks := c1195bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1195 (by decide +kernel)
def c1256bounds : List (ℕ × ℕ) := [(12,4),(13,5)]
def c1256tree : CapTree := (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf))))
theorem c1256 : PaidIndex 34 1256 := by
  have sub : c1256bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1256bounds.Sublist Caps127u1.bounds)
  exact c1256tree.paid (domain := p127.wheel) (blocks := c1256bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1256 (by decide +kernel)
def c1275bounds : List (ℕ × ℕ) := [(7,3)]
def c1275tree : CapTree := (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf))) (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.cut (.slab (.slab .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf))))
theorem c1275 : PaidIndex 34 1275 := by
  have sub : c1275bounds ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : c1275bounds.Sublist Caps127u1.bounds)
  exact c1275tree.paid (domain := p127.wheel) (blocks := c1275bounds) (fun c h => Caps127u1.sound c (sub h)) 34 1275 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 34 j } := [⟨1176, c1176⟩,⟨1177, c1177⟩,⟨1178, c1178⟩,⟨1179, c1179⟩,⟨1180, c1180⟩,⟨1181, c1181⟩,⟨1182, c1182⟩,⟨1183, c1183⟩,⟨1184, c1184⟩,⟨1185, c1185⟩,⟨1186, c1186⟩,⟨1187, c1187⟩,⟨1188, c1188⟩,⟨1189, c1189⟩,⟨1190, c1190⟩,⟨1191, c1191⟩,⟨1192, c1192⟩,⟨1193, c1193⟩,⟨1194, c1194⟩,⟨1195, c1195⟩,⟨1256, c1256⟩,⟨1275, c1275⟩]
def batch : PaidBatch 34 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 22 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow34Part07

namespace LegendreP2.Proofs.H25.Wheel34
def batch : PaidBatch 34 := LayerRow34.batch |>.merge WheelTables.WheelRow34Part00.batch |>.merge WheelTables.WheelRow34Part01.batch |>.merge WheelTables.WheelRow34Part02.batch |>.merge WheelTables.WheelRow34Part03.batch |>.merge WheelTables.WheelRow34Part04.batch |>.merge WheelTables.WheelRow34Part05.batch |>.merge WheelTables.WheelRow34Part06.batch |>.merge WheelTables.WheelRow34Part07.batch
def slots : List ℕ := [1006, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1256, 1257, 1264, 1265, 1266, 1267, 1268, 1269, 1275, 1276, 1277]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 34 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 199 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel34
