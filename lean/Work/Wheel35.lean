import CapsGroup113
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1032bounds : List (ℕ × ℕ) := [(44790,6275),(45255,6328),(45765,6394),(46335,6467),(46995,6546),(47640,6640),(48375,6731),(49080,6833),(49890,6934),(50835,7048),(51945,7182),(53160,7338),(53220,7351),(53580,7397),(53910,7447),(54255,7491),(54450,7512),(54645,7540),(54975,7580),(55110,7593),(55620,7657),(56190,7731),(56865,7809),(57630,7904),(58440,8009),(59355,8123),(60330,8249),(61455,8384),(62670,8539),(63975,8711),(65415,8890),(65475,8902)]
def c1032tree : CapTree := (.slab .leaf .leaf)
theorem c1032 : PaidIndex 35 1032 := by
  have sub : c1032bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1032bounds.Sublist Caps113u15.bounds)
  exact c1032tree.paid (domain := p113.wheel) (blocks := c1032bounds) (fun c h => Caps113u15.sound c (sub h)) 35 1032 (by decide +kernel)
def c1033bounds : List (ℕ × ℕ) := [(43110,6056),(43425,6101),(43815,6146),(44280,6201),(44745,6267),(45285,6334),(45930,6410),(46635,6499),(47340,6600),(48120,6701),(48885,6810),(49815,6920),(50850,7051),(51180,7083),(51510,7124),(51900,7172),(52050,7198),(52320,7224),(52740,7281),(52890,7306),(53175,7342),(53610,7403),(54030,7462),(54525,7523),(55095,7591),(55695,7670),(56370,7753),(57135,7846),(58020,7955),(58965,8078),(59985,8210),(61140,8352),(62520,8513),(62955,8574)]
def c1033tree : CapTree := (.slab .leaf .leaf)
theorem c1033 : PaidIndex 35 1033 := by
  have sub : c1033bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1033bounds.Sublist Caps113u15.bounds)
  exact c1033tree.paid (domain := p113.wheel) (blocks := c1033bounds) (fun c h => Caps113u15.sound c (sub h)) 35 1033 (by decide +kernel)
def c1034bounds : List (ℕ × ℕ) := [(41445,5836),(41670,5873),(41955,5905),(42255,5946),(42570,5989),(42930,6031),(43335,6085),(43770,6139),(44295,6203),(44790,6275),(45390,6348),(46110,6433),(46860,6534),(47640,6640),(48525,6752),(49035,6825),(49095,6837),(49170,6844),(49260,6855),(49410,6865),(49470,6876),(49605,6889),(49770,6913),(49920,6937),(50070,6958),(50265,6981),(50550,7008),(50565,7011),(50835,7048),(50895,7055),(51195,7086),(51600,7138),(52020,7194),(52500,7250),(52950,7317),(53445,7382),(53955,7451),(54525,7523),(55140,7600),(55815,7688),(56670,7782),(57585,7901),(58590,8029),(59715,8169),(60525,8270)]
def c1034tree : CapTree := (.slab .leaf .leaf)
theorem c1034 : PaidIndex 35 1034 := by
  have sub : c1034bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1034bounds.Sublist Caps113u15.bounds)
  exact c1034tree.paid (domain := p113.wheel) (blocks := c1034bounds) (fun c h => Caps113u15.sound c (sub h)) 35 1034 (by decide +kernel)
def c1035bounds : List (ℕ × ℕ) := [(39915,5633),(40215,5670),(40560,5713),(40845,5761),(41145,5801),(41475,5844),(41790,5891),(42150,5934),(42555,5988),(43005,6045),(43500,6109),(44070,6179),(44715,6260),(45405,6350),(46245,6448),(47130,6568),(47235,6580),(47340,6600),(47460,6614),(47535,6630),(47640,6640),(47775,6656),(47895,6673),(48060,6689),(48090,6695),(48210,6712),(48390,6733),(48570,6761),(48765,6786),(48900,6813),(48960,6821),(49080,6833),(49350,6856),(49635,6894),(49890,6934),(50130,6970),(50520,7001),(50925,7059),(51420,7113),(51960,7185),(52575,7259),(53190,7345),(53760,7429),(54450,7512),(55200,7607),(56010,7713),(57000,7826),(58170,7963),(58200,7970)]
def c1035tree : CapTree := (.slab .leaf .leaf)
theorem c1035 : PaidIndex 35 1035 := by
  have sub : c1035bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1035bounds.Sublist Caps113u15.bounds)
  exact c1035tree.paid (domain := p113.wheel) (blocks := c1035bounds) (fun c h => Caps113u15.sound c (sub h)) 35 1035 (by decide +kernel)
def c1036bounds : List (ℕ × ℕ) := [(38850,5496),(39030,5523),(39195,5549),(39510,5574),(39825,5619),(40140,5661),(40470,5707),(40815,5754),(41160,5803),(41535,5853),(41955,5905),(42405,5965),(42900,6029),(43425,6101),(44025,6173),(44730,6261),(45465,6361),(45990,6420),(46110,6433),(46245,6448),(46320,6463),(46335,6467),(46470,6480),(46635,6499),(46770,6521),(46890,6541),(47085,6559),(47115,6566),(47250,6582),(47385,6608),(47520,6626),(47700,6647),(47880,6670),(48090,6695),(48330,6727),(48555,6758),(48780,6788),(48960,6821),(49215,6848),(49500,6881),(49830,6922),(50130,6970),(50565,7011),(51090,7073),(51690,7145),(52350,7230),(52980,7323),(53670,7411),(54345,7506),(55140,7600),(55950,7705)]
def c1036tree : CapTree := (.slab .leaf .leaf)
theorem c1036 : PaidIndex 35 1036 := by
  have sub : c1036bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1036bounds.Sublist Caps113u15.bounds)
  exact c1036tree.paid (domain := p113.wheel) (blocks := c1036bounds) (fun c h => Caps113u15.sound c (sub h)) 35 1036 (by decide +kernel)
def c1037bounds : List (ℕ × ℕ) := [(38830,5435),(39550,5528),(40350,5629),(41190,5742),(42150,5864),(43190,6001),(44370,6148),(45690,6316),(45910,6342),(45920,6345),(46590,6429),(47280,6524),(48120,6620),(49030,6738),(49980,6866),(51010,6999),(52220,7143),(53500,7311),(54510,7434)]
def c1037tree : CapTree := (.slab .leaf .leaf)
theorem c1037 : PaidIndex 35 1037 := by
  have sub : c1037bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1037bounds.Sublist Caps113u10.bounds)
  exact c1037tree.paid (domain := p113.wheel) (blocks := c1037bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1037 (by decide +kernel)
def c1038bounds : List (ℕ × ℕ) := [(37280,5237),(37880,5312),(38520,5396),(39240,5490),(40000,5592),(40830,5698),(41790,5819),(42870,5955),(44090,6110),(44100,6111),(44650,6182),(45260,6259),(45320,6270),(45920,6345),(46630,6435),(47400,6537),(48310,6644),(49260,6772),(50260,6904),(51420,7044),(52740,7207),(53800,7348)]
def c1038tree : CapTree := (.slab .leaf .leaf)
theorem c1038 : PaidIndex 35 1038 := by
  have sub : c1038bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1038bounds.Sublist Caps113u10.bounds)
  exact c1038tree.paid (domain := p113.wheel) (blocks := c1038bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1038 (by decide +kernel)
def c1039bounds : List (ℕ × ℕ) := [(35840,5058),(36400,5125),(37030,5205),(37760,5294),(38540,5400),(39410,5510),(40380,5635),(41440,5773),(42420,5899),(42610,5926),(42960,5967),(43570,6042),(43600,6047),(44210,6128),(44920,6217),(45700,6318),(46580,6427),(47520,6550),(48560,6683),(49700,6829),(50960,6990),(51730,7088)]
def c1039tree : CapTree := (.slab .leaf .leaf)
theorem c1039 : PaidIndex 35 1039 := by
  have sub : c1039bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1039bounds.Sublist Caps113u10.bounds)
  exact c1039tree.paid (domain := p113.wheel) (blocks := c1039bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1039 (by decide +kernel)
def c1040bounds : List (ℕ × ℕ) := [(34560,4877),(35110,4949),(35620,5028),(36170,5101),(36830,5179),(37590,5274),(38430,5382),(39350,5503),(40380,5635),(40740,5683),(41160,5737),(41540,5783),(41660,5798),(41950,5832),(42180,5867),(42720,5940),(43350,6018),(44050,6106),(44800,6205),(45660,6309),(46600,6432),(47650,6563),(48730,6711),(49740,6837)]
def c1040tree : CapTree := (.slab .leaf .leaf)
theorem c1040 : PaidIndex 35 1040 := by
  have sub : c1040bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1040bounds.Sublist Caps113u10.bounds)
  exact c1040tree.paid (domain := p113.wheel) (blocks := c1040bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1040 (by decide +kernel)
def c1041bounds : List (ℕ × ℕ) := [(33120,4697),(33450,4742),(33900,4792),(34360,4856),(34890,4920),(35430,4998),(35990,5075),(36680,5155),(37440,5254),(38280,5363),(39080,5471),(39190,5482),(39370,5506),(39660,5546),(39970,5587),(40200,5613),(40360,5631),(40750,5687),(41190,5742),(41680,5803),(42210,5872),(42810,5946),(43470,6032),(44170,6123),(44980,6224),(45850,6338),(46840,6459),(47820,6583)]
def c1041tree : CapTree := (.slab .leaf .leaf)
theorem c1041 : PaidIndex 35 1041 := by
  have sub : c1041bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1041bounds.Sublist Caps113u10.bounds)
  exact c1041tree.paid (domain := p113.wheel) (blocks := c1041bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1041 (by decide +kernel)
def c1042bounds : List (ℕ × ℕ) := [(31860,4536),(32170,4576),(32530,4622),(32940,4671),(33370,4731),(33900,4792),(34480,4869),(35130,4953),(35780,5046),(36500,5140),(37340,5244),(37630,5278),(37920,5317),(38220,5358),(38290,5364),(38540,5400),(38830,5435),(38900,5445),(39300,5496),(39700,5553),(40180,5610),(40710,5678),(41270,5753),(41950,5832),(42670,5928),(43430,6030),(44290,6137),(45260,6259),(45980,6357)]
def c1042tree : CapTree := (.slab .leaf .leaf)
theorem c1042 : PaidIndex 35 1042 := by
  have sub : c1042bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1042bounds.Sublist Caps113u10.bounds)
  exact c1042tree.paid (domain := p113.wheel) (blocks := c1042bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1042 (by decide +kernel)
def c1043bounds : List (ℕ × ℕ) := [(30660,4376),(30940,4415),(31260,4455),(31570,4500),(31920,4545),(32340,4594),(32780,4657),(33300,4719),(33900,4792),(34600,4881),(35310,4980),(36060,5084),(36090,5091),(36300,5112),(36510,5141),(36770,5171),(36960,5191),(37080,5207),(37360,5249),(37380,5250),(37760,5294),(38110,5348),(38520,5396),(38970,5456),(39460,5519),(39970,5587),(40560,5660),(41210,5745),(41970,5836),(42750,5944),(43630,6054),(44210,6128)]
def c1043tree : CapTree := (.slab .leaf .leaf)
theorem c1043 : PaidIndex 35 1043 := by
  have sub : c1043bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1043bounds.Sublist Caps113u10.bounds)
  exact c1043tree.paid (domain := p113.wheel) (blocks := c1043bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1043 (by decide +kernel)
def c1044bounds : List (ℕ × ℕ) := [(30280,4329),(30610,4367),(30940,4415),(31350,4462),(31750,4521),(32220,4579),(32710,4647),(33280,4718),(33960,4800),(34690,4897),(35450,5002),(35670,5034),(35850,5060),(35950,5070),(36070,5086),(36320,5117),(36630,5152),(36980,5197),(37350,5246),(37780,5299),(38230,5360),(38780,5424),(39340,5501),(39930,5581),(40600,5664),(41310,5759),(42120,5860),(42510,5913)]
def c1044tree : CapTree := (.slab .leaf .leaf)
theorem c1044 : PaidIndex 35 1044 := by
  have sub : c1044bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1044bounds.Sublist Caps113u10.bounds)
  exact c1044tree.paid (domain := p113.wheel) (blocks := c1044bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1044 (by decide +kernel)
def c1045bounds : List (ℕ × ℕ) := [(29450,4222),(29700,4247),(29970,4286),(30240,4322),(30560,4363),(30900,4409),(31290,4459),(31680,4513),(32150,4572),(32640,4640),(33220,4709),(33900,4792),(34650,4889),(34800,4908),(35040,4939),(35280,4974),(35440,5000),(35490,5008),(35510,5008),(35750,5041),(35990,5075),(36230,5108),(36510,5141),(36860,5182),(37240,5231),(37660,5284),(38100,5344),(38620,5408),(39190,5482),(39810,5563),(40500,5649),(41250,5748),(41950,5832)]
def c1045tree : CapTree := (.slab .leaf .leaf)
theorem c1045 : PaidIndex 35 1045 := by
  have sub : c1045bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1045bounds.Sublist Caps113u10.bounds)
  exact c1045tree.paid (domain := p113.wheel) (blocks := c1045bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1045 (by decide +kernel)
def c1046bounds : List (ℕ × ℕ) := [(28380,4076),(28580,4106),(28780,4134),(29010,4164),(29280,4196),(29550,4236),(29860,4275),(30220,4319),(30630,4370),(31120,4431),(31590,4502),(32140,4570),(32720,4649),(33390,4733),(33520,4750),(33720,4770),(33950,4798),(34210,4831),(34470,4866),(34590,4879),(34750,4904),(35070,4945),(35380,4990),(35680,5035),(36000,5077),(36380,5123),(36810,5175),(37280,5237),(37840,5304),(38440,5384),(39070,5469),(39730,5560),(40520,5654),(40870,5702)]
def c1046tree : CapTree := (.slab .leaf .leaf)
theorem c1046 : PaidIndex 35 1046 := by
  have sub : c1046bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1046bounds.Sublist Caps113u10.bounds)
  exact c1046tree.paid (domain := p113.wheel) (blocks := c1046bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1046 (by decide +kernel)
def c1047bounds : List (ℕ × ℕ) := [(27270,3933),(27450,3956),(27640,3982),(27850,4010),(28100,4040),(28390,4077),(28670,4120),(28950,4158),(29310,4201),(29720,4252),(30170,4312),(30660,4376),(31230,4449),(31820,4530),(32130,4569),(32280,4586),(32410,4608),(32510,4617),(32550,4624),(32700,4645),(32910,4668),(33120,4697),(33270,4717),(33330,4725),(33600,4756),(33940,4796),(34270,4844),(34650,4889),(35070,4945),(35460,5004),(35850,5060),(36320,5117),(36870,5183),(37490,5263),(38130,5350),(38890,5443),(39300,5496)]
def c1047tree : CapTree := (.slab .leaf .leaf)
theorem c1047 : PaidIndex 35 1047 := by
  have sub : c1047bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1047bounds.Sublist Caps113u10.bounds)
  exact c1047tree.paid (domain := p113.wheel) (blocks := c1047bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1047 (by decide +kernel)
def c1048bounds : List (ℕ × ℕ) := [(26320,3799),(26560,3830),(26810,3864),(27070,3901),(27300,3939),(27570,3970),(27860,4012),(28230,4053),(28590,4108),(28950,4158),(29370,4213),(29850,4272),(30400,4344),(30890,4407),(31000,4421),(31030,4424),(31140,4435),(31260,4455),(31430,4474),(31560,4497),(31680,4513),(31690,4516),(31860,4536),(32010,4549),(32060,4558),(32300,4589),(32530,4622),(32770,4656),(33070,4690),(33390,4733),(33760,4778),(34210,4831),(34680,4895),(35210,4964),(35730,5039),(36300,5112),(36970,5195),(37740,5292),(37780,5299)]
def c1048tree : CapTree := (.slab .leaf .leaf)
theorem c1048 : PaidIndex 35 1048 := by
  have sub : c1048bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1048bounds.Sublist Caps113u10.bounds)
  exact c1048tree.paid (domain := p113.wheel) (blocks := c1048bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1048 (by decide +kernel)
def c1049bounds : List (ℕ × ℕ) := [(25270,3668),(25430,3688),(25590,3709),(25800,3735),(26020,3765),(26300,3797),(26610,3837),(26940,3883),(27260,3932),(27620,3978),(28010,4031),(28440,4087),(28910,4150),(29410,4218),(29720,4252),(29820,4266),(29930,4281),(30000,4292),(30050,4296),(30170,4312),(30300,4331),(30450,4349),(30630,4370),(30660,4376),(30800,4392),(30840,4397),(31090,4427),(31360,4463),(31590,4502),(31850,4535),(32150,4572),(32500,4615),(32890,4664),(33300,4719),(33770,4780),(34290,4848),(34890,4920),(35520,5009),(36160,5099),(36330,5118)]
def c1049tree : CapTree := (.slab .leaf .leaf)
theorem c1049 : PaidIndex 35 1049 := by
  have sub : c1049bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1049bounds.Sublist Caps113u10.bounds)
  exact c1049tree.paid (domain := p113.wheel) (blocks := c1049bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1049 (by decide +kernel)
def c1050bounds : List (ℕ × ℕ) := [(24360,3540),(24540,3564),(24720,3589),(24900,3614),(25110,3642),(25300,3673),(25550,3700),(25850,3738),(26140,3781),(26500,3824),(26880,3876),(27260,3932),(27670,3988),(28160,4047),(28540,4102),(28580,4106),(28620,4112),(28650,4117),(28670,4120),(28690,4123),(28750,4128),(28790,4136),(28830,4143),(28890,4148),(28940,4157),(29010,4164),(29050,4173),(29160,4180),(29260,4194),(29280,4196),(29370,4213),(29470,4226),(29610,4240),(29630,4244),(29780,4260),(29950,4284),(30130,4309),(30310,4334),(30510,4359),(30780,4389),(31110,4429),(31460,4477),(31800,4527),(32170,4576),(32560,4628),(33020,4685),(33520,4750),(34120,4823),(34810,4910),(34930,4929)]
def c1050tree : CapTree := (.slab .leaf .leaf)
theorem c1050 : PaidIndex 35 1050 := by
  have sub : c1050bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1050bounds.Sublist Caps113u10.bounds)
  exact c1050tree.paid (domain := p113.wheel) (blocks := c1050bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1050 (by decide +kernel)
def c1051bounds : List (ℕ × ℕ) := [(23520,3423),(23710,3455),(23900,3483),(24150,3510),(24420,3547),(24710,3587),(24970,3629),(25270,3668),(25620,3712),(26010,3763),(26470,3820),(26970,3888),(27480,3960),(27490,3963),(27590,3973),(27660,3986),(27760,3997),(27860,4012),(27990,4025),(28080,4036),(28150,4045),(28320,4067),(28470,4092),(28510,4097),(28630,4113),(28790,4136),(28950,4158),(29190,4184),(29410,4218),(29700,4247),(30000,4292),(30310,4334),(30710,4380),(31160,4438),(31590,4502),(32090,4565),(32610,4636),(33250,4713),(33580,4753)]
def c1051tree : CapTree := (.slab .leaf .leaf)
theorem c1051 : PaidIndex 35 1051 := by
  have sub : c1051bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1051bounds.Sublist Caps113u10.bounds)
  exact c1051tree.paid (domain := p113.wheel) (blocks := c1051bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1051 (by decide +kernel)
def c1052bounds : List (ℕ × ℕ) := [(22520,3302),(22680,3313),(22850,3340),(23060,3365),(23290,3395),(23570,3429),(23820,3469),(24120,3507),(24450,3552),(24810,3600),(25170,3652),(25570,3705),(26020,3765),(26480,3822),(26570,3831),(26600,3835),(26730,3852),(26840,3871),(26950,3886),(27090,3903),(27130,3912),(27210,3923),(27320,3941),(27430,3954),(27450,3956),(27600,3974),(27760,3997),(27960,4021),(28170,4049),(28390,4077),(28620,4112),(28830,4143),(29090,4176),(29370,4213),(29730,4254),(30120,4305),(30560,4363),(31050,4425),(31560,4497),(32140,4570),(32290,4588)]
def c1052tree : CapTree := (.slab .leaf .leaf)
theorem c1052 : PaidIndex 35 1052 := by
  have sub : c1052bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1052bounds.Sublist Caps113u10.bounds)
  exact c1052tree.paid (domain := p113.wheel) (blocks := c1052bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1052 (by decide +kernel)
def c1053bounds : List (ℕ × ℕ) := [(21690,3183),(21790,3198),(21900,3212),(22020,3227),(22160,3246),(22320,3266),(22450,3290),(22660,3310),(22850,3340),(23070,3367),(23320,3401),(23600,3438),(23880,3479),(24220,3519),(24580,3570),(24930,3622),(25310,3674),(25620,3712),(25770,3731),(25890,3743),(26160,3785),(26320,3799),(26390,3810),(26500,3824),(26860,3873),(27230,3927),(27630,3980),(27720,3991),(27930,4020),(28100,4040),(28170,4049),(28420,4083),(28590,4108),(28630,4113),(28670,4120),(28940,4157),(29280,4196),(29690,4246),(30120,4305),(30610,4367),(31050,4425)]
def c1053tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1053 : PaidIndex 35 1053 := by
  have sub : c1053bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1053bounds.Sublist Caps113u10.bounds)
  exact c1053tree.paid (domain := p113.wheel) (blocks := c1053bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1053 (by decide +kernel)
def c1054bounds : List (ℕ × ℕ) := [(20860,3072),(20970,3080),(21120,3098),(21280,3121),(21420,3145),(21560,3165),(21690,3183),(21860,3204),(22040,3230),(22260,3257),(22440,3289),(22680,3313),(22910,3350),(23180,3384),(23530,3424),(23870,3476),(24260,3527),(24660,3578),(24700,3585),(24900,3614),(25140,3649),(25390,3684),(25690,3721),(26020,3765),(26430,3811),(26700,3846),(26860,3873),(26890,3880),(27110,3908),(27270,3933),(27310,3940),(27530,3969),(27570,3970),(27810,4007),(28110,4042),(28430,4086),(28770,4131),(29170,4181),(29610,4240),(29850,4272)]
def c1054tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1054 : PaidIndex 35 1054 := by
  have sub : c1054bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1054bounds.Sublist Caps113u10.bounds)
  exact c1054tree.paid (domain := p113.wheel) (blocks := c1054bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1054 (by decide +kernel)
def c1055bounds : List (ℕ × ℕ) := [(20060,2961),(20100,2968),(20170,2974),(20240,2984),(20290,2993),(20340,3002),(20370,3006),(20420,3012),(20480,3021),(20550,3029),(20620,3040),(20740,3050),(20840,3068),(20980,3083),(21170,3103),(21340,3131),(21510,3155),(21680,3182),(21870,3206),(22060,3235),(22290,3264),(22500,3298),(22800,3329),(23100,3371),(23440,3417),(23680,3448),(23810,3468),(23850,3474),(24030,3499),(24230,3521),(24250,3526),(24430,3550),(24490,3558),(24740,3593),(24970,3629),(25240,3663),(25560,3703),(25570,3705),(25690,3721),(25850,3738),(25910,3749),(25990,3762),(26140,3781),(26330,3801),(26350,3804),(26480,3822),(26580,3833),(26820,3867),(27090,3903),(27330,3942),(27610,3977),(27910,4018),(28270,4061),(28630,4113),(28700,4126)]
def c1055tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1055 : PaidIndex 35 1055 := by
  have sub : c1055bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1055bounds.Sublist Caps113u10.bounds)
  exact c1055tree.paid (domain := p113.wheel) (blocks := c1055bounds) (fun c h => Caps113u10.sound c (sub h)) 35 1055 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1032, c1032⟩,⟨1033, c1033⟩,⟨1034, c1034⟩,⟨1035, c1035⟩,⟨1036, c1036⟩,⟨1037, c1037⟩,⟨1038, c1038⟩,⟨1039, c1039⟩,⟨1040, c1040⟩,⟨1041, c1041⟩,⟨1042, c1042⟩,⟨1043, c1043⟩,⟨1044, c1044⟩,⟨1045, c1045⟩,⟨1046, c1046⟩,⟨1047, c1047⟩,⟨1048, c1048⟩,⟨1049, c1049⟩,⟨1050, c1050⟩,⟨1051, c1051⟩,⟨1052, c1052⟩,⟨1053, c1053⟩,⟨1054, c1054⟩,⟨1055, c1055⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1056bounds : List (ℕ × ℕ) := [(19392,2810),(19480,2828),(19596,2841),(19728,2858),(19884,2877),(20068,2900),(20244,2927),(20416,2953),(20616,2978),(20844,3007),(21116,3040),(21408,3080),(21740,3122),(22092,3171),(22480,3222),(22900,3279),(23392,3340),(23964,3412),(24620,3495),(25268,3591),(25980,3685),(26796,3789),(27596,3892)]
def c1056tree : CapTree := .leaf
theorem c1056 : PaidIndex 35 1056 := by
  have sub : c1056bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1056bounds.Sublist Caps113u4.bounds)
  exact c1056tree.paid (domain := p113.wheel) (blocks := c1056bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1056 (by decide +kernel)
def c1057bounds : List (ℕ × ℕ) := [(18636,2708),(18736,2720),(18844,2735),(18924,2750),(18996,2762),(19128,2772),(19264,2792),(19404,2811),(19524,2832),(19664,2850),(19824,2869),(20020,2893),(20204,2922),(20376,2948),(20584,2974),(20832,3004),(21116,3040),(21432,3082),(21780,3128),(22164,3179),(22548,3235),(22984,3291),(23520,3355),(24120,3433),(24772,3519),(25464,3616),(26256,3716),(26532,3753)]
def c1057tree : CapTree := .leaf
theorem c1057 : PaidIndex 35 1057 := by
  have sub : c1057bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1057bounds.Sublist Caps113u4.bounds)
  exact c1057tree.paid (domain := p113.wheel) (blocks := c1057bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1057 (by decide +kernel)
def c1058bounds : List (ℕ × ℕ) := [(18160,2644),(18228,2654),(18300,2664),(18416,2675),(18528,2692),(18636,2708),(18760,2724),(18868,2742),(18972,2758),(19128,2772),(19280,2796),(19440,2818),(19596,2841),(19780,2864),(19956,2891),(20172,2917),(20376,2948),(20616,2978),(20916,3013),(21260,3057),(21608,3107),(21992,3158),(22432,3214),(22900,3279),(23444,3347),(24060,3427),(24752,3517),(25484,3618),(25512,3624)]
def c1058tree : CapTree := .leaf
theorem c1058 : PaidIndex 35 1058 := by
  have sub : c1058bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1058bounds.Sublist Caps113u4.bounds)
  exact c1058tree.paid (domain := p113.wheel) (blocks := c1058bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1058 (by decide +kernel)
def c1059bounds : List (ℕ × ℕ) := [(17912,2612),(17984,2620),(18064,2630),(18156,2642),(18240,2655),(18336,2668),(18452,2682),(18572,2699),(18688,2716),(18828,2733),(18944,2754),(19120,2771),(19284,2797),(19452,2820),(19628,2845),(19844,2871),(20076,2901),(20300,2936),(20552,2969),(20840,3006),(21184,3048),(21520,3098),(21924,3148),(22392,3207),(22860,3274),(23424,3344),(24052,3426),(24756,3518),(24852,3529)]
def c1059tree : CapTree := .leaf
theorem c1059 : PaidIndex 35 1059 := by
  have sub : c1059bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1059bounds.Sublist Caps113u4.bounds)
  exact c1059tree.paid (domain := p113.wheel) (blocks := c1059bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1059 (by decide +kernel)
def c1060bounds : List (ℕ × ℕ) := [(17240,2520),(17288,2527),(17332,2534),(17376,2540),(17436,2547),(17500,2556),(17576,2565),(17648,2576),(17712,2587),(17772,2596),(17848,2605),(17932,2616),(18032,2628),(18156,2642),(18280,2661),(18440,2679),(18604,2703),(18800,2727),(18956,2755),(19184,2778),(19404,2811),(19624,2844),(19880,2876),(20152,2914),(20420,2954),(20764,2993),(21136,3043),(21520,3098),(21968,3154),(22472,3220),(23016,3294),(23644,3374),(24368,3466),(24528,3486)]
def c1060tree : CapTree := .leaf
theorem c1060 : PaidIndex 35 1060 := by
  have sub : c1060bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1060bounds.Sublist Caps113u4.bounds)
  exact c1060tree.paid (domain := p113.wheel) (blocks := c1060bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1060 (by decide +kernel)
def c1061bounds : List (ℕ × ℕ) := [(16860,2470),(17228,2517),(17632,2572),(18072,2632),(18568,2698),(19128,2772),(19628,2845),(19700,2855),(19904,2882),(20140,2913),(20208,2923),(20544,2967),(20932,3017),(21376,3074),(21864,3139),(22404,3210),(22976,3290),(23584,3365)]
def c1061tree : CapTree := (.slab .leaf .leaf)
theorem c1061 : PaidIndex 35 1061 := by
  have sub : c1061bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1061bounds.Sublist Caps113u4.bounds)
  exact c1061tree.paid (domain := p113.wheel) (blocks := c1061bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1061 (by decide +kernel)
def c1062bounds : List (ℕ × ℕ) := [(16212,2385),(16524,2426),(16872,2473),(17276,2525),(17700,2584),(18188,2649),(18752,2722),(18880,2743),(19184,2778),(19356,2806),(19376,2809),(19464,2824),(19800,2865),(20152,2914),(20540,2966),(20992,3023),(21480,3089),(22012,3162),(22592,3240),(22676,3249)]
def c1062tree : CapTree := (.slab .leaf .leaf)
theorem c1062 : PaidIndex 35 1062 := by
  have sub : c1062bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1062bounds.Sublist Caps113u4.bounds)
  exact c1062tree.paid (domain := p113.wheel) (blocks := c1062bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1062 (by decide +kernel)
def c1063bounds : List (ℕ × ℕ) := [(15584,2300),(15848,2336),(16156,2376),(16500,2422),(16876,2474),(17304,2529),(17764,2594),(18160,2644),(18296,2663),(18436,2678),(18640,2709),(18732,2719),(18996,2762),(19328,2801),(19664,2850),(20068,2900),(20480,2959),(20948,3020),(21480,3089),(21804,3131)]
def c1063tree : CapTree := (.slab .leaf .leaf)
theorem c1063 : PaidIndex 35 1063 := by
  have sub : c1063bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1063bounds.Sublist Caps113u4.bounds)
  exact c1063tree.paid (domain := p113.wheel) (blocks := c1063bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1063 (by decide +kernel)
def c1064bounds : List (ℕ × ℕ) := [(15000,2223),(15272,2258),(15576,2297),(15896,2344),(16260,2392),(16668,2447),(17140,2509),(17492,2554),(17672,2580),(17720,2589),(17936,2617),(18000,2622),(18316,2665),(18648,2711),(18988,2761),(19404,2811),(19856,2873),(20312,2939),(20844,3007),(20964,3021)]
def c1064tree : CapTree := (.slab .leaf .leaf)
theorem c1064 : PaidIndex 35 1064 := by
  have sub : c1064bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1064bounds.Sublist Caps113u4.bounds)
  exact c1064tree.paid (domain := p113.wheel) (blocks := c1064bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1064 (by decide +kernel)
def c1065bounds : List (ℕ × ℕ) := [(14432,2142),(14656,2173),(14884,2207),(15152,2242),(15456,2281),(15792,2328),(16176,2378),(16600,2436),(16772,2459),(16952,2485),(17072,2500),(17164,2511),(17256,2523),(17404,2543),(17656,2578),(17932,2616),(18244,2656),(18604,2703),(18960,2756),(19384,2809),(19848,2872),(20156,2915)]
def c1065tree : CapTree := (.slab .leaf .leaf)
theorem c1065 : PaidIndex 35 1065 := by
  have sub : c1065bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1065bounds.Sublist Caps113u4.bounds)
  exact c1065tree.paid (domain := p113.wheel) (blocks := c1065bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1065 (by decide +kernel)
def c1066bounds : List (ℕ × ℕ) := [(14252,2117),(14472,2149),(14708,2182),(14944,2217),(15236,2253),(15576,2297),(15928,2348),(16348,2401),(16552,2430),(16600,2436),(16752,2455),(16944,2484),(17192,2513),(17448,2550),(17716,2588),(18028,2626),(18384,2674),(18788,2726),(19224,2786),(19380,2809)]
def c1066tree : CapTree := (.slab .leaf .leaf)
theorem c1066 : PaidIndex 35 1066 := by
  have sub : c1066bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1066bounds.Sublist Caps113u4.bounds)
  exact c1066tree.paid (domain := p113.wheel) (blocks := c1066bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1066 (by decide +kernel)
def c1067bounds : List (ℕ × ℕ) := [(13896,2067),(14112,2098),(14364,2130),(14604,2169),(14872,2205),(15192,2246),(15556,2294),(15932,2349),(16132,2372),(16304,2396),(16388,2406),(16496,2421),(16684,2450),(16900,2478),(17148,2510),(17436,2547),(17732,2590),(18100,2634),(18504,2688),(18908,2748),(19128,2772)]
def c1067tree : CapTree := (.slab .leaf .leaf)
theorem c1067 : PaidIndex 35 1067 := by
  have sub : c1067bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1067bounds.Sublist Caps113u4.bounds)
  exact c1067tree.paid (domain := p113.wheel) (blocks := c1067bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1067 (by decide +kernel)
def c1068bounds : List (ℕ × ℕ) := [(13360,1995),(13580,2022),(13808,2055),(14052,2090),(14336,2127),(14604,2169),(14908,2210),(15264,2256),(15516,2288),(15680,2310),(15840,2334),(15972,2353),(16028,2358),(16216,2386),(16440,2414),(16672,2448),(16924,2482),(17240,2520),(17584,2567),(17964,2617),(18416,2675),(18636,2708)]
def c1068tree : CapTree := (.slab .leaf .leaf)
theorem c1068 : PaidIndex 35 1068 := by
  have sub : c1068bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1068bounds.Sublist Caps113u4.bounds)
  exact c1068tree.paid (domain := p113.wheel) (blocks := c1068bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1068 (by decide +kernel)
def c1069bounds : List (ℕ × ℕ) := [(12852,1924),(13028,1949),(13200,1975),(13400,2001),(13648,2032),(13908,2069),(14204,2109),(14508,2154),(14848,2199),(14872,2205),(14948,2218),(15040,2229),(15156,2243),(15216,2251),(15280,2260),(15368,2271),(15444,2279),(15608,2303),(15792,2328),(15988,2355),(16204,2384),(16448,2417),(16708,2453),(17008,2492),(17360,2536),(17720,2589),(17916,2613)]
def c1069tree : CapTree := (.slab .leaf .leaf)
theorem c1069 : PaidIndex 35 1069 := by
  have sub : c1069bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1069bounds.Sublist Caps113u4.bounds)
  exact c1069tree.paid (domain := p113.wheel) (blocks := c1069bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1069 (by decide +kernel)
def c1070bounds : List (ℕ × ℕ) := [(12340,1854),(12480,1873),(12620,1894),(12780,1915),(12956,1940),(13156,1966),(13368,1997),(13620,2029),(13896,2067),(14204,2109),(14312,2123),(14404,2137),(14476,2150),(14520,2156),(14552,2161),(14644,2172),(14740,2186),(14784,2190),(14848,2199),(14944,2217),(15052,2231),(15192,2246),(15340,2268),(15524,2290),(15720,2316),(15924,2347),(16172,2377),(16440,2414),(16732,2454),(17044,2498),(17228,2517)]
def c1070tree : CapTree := (.slab .leaf .leaf)
theorem c1070 : PaidIndex 35 1070 := by
  have sub : c1070bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1070bounds.Sublist Caps113u4.bounds)
  exact c1070tree.paid (domain := p113.wheel) (blocks := c1070bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1070 (by decide +kernel)
def c1071bounds : List (ℕ × ℕ) := [(11912,1793),(12076,1816),(12264,1841),(12456,1870),(12668,1899),(12912,1932),(13172,1969),(13476,2009),(13780,2052),(13808,2055),(13896,2067),(14016,2084),(14152,2102),(14184,2106),(14224,2112),(14312,2123),(14460,2146),(14604,2169),(14784,2190),(14944,2217),(15148,2241),(15384,2272),(15664,2307),(15932,2349),(16244,2390),(16564,2432)]
def c1071tree : CapTree := (.slab .leaf .leaf)
theorem c1071 : PaidIndex 35 1071 := by
  have sub : c1071bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1071bounds.Sublist Caps113u4.bounds)
  exact c1071tree.paid (domain := p113.wheel) (blocks := c1071bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1071 (by decide +kernel)
def c1072bounds : List (ℕ × ℕ) := [(11440,1732),(11580,1750),(11724,1771),(11912,1793),(12108,1822),(12332,1852),(12564,1886),(12828,1922),(13128,1962),(13248,1981),(13352,1993),(13472,2008),(13476,2009),(13612,2028),(13688,2041),(13744,2048),(13900,2068),(14068,2091),(14252,2117),(14440,2143),(14656,2173),(14872,2205),(15108,2238),(15396,2273),(15720,2316),(15924,2347)]
def c1072tree : CapTree := (.slab .leaf .leaf)
theorem c1072 : PaidIndex 35 1072 := by
  have sub : c1072bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1072bounds.Sublist Caps113u4.bounds)
  exact c1072tree.paid (domain := p113.wheel) (blocks := c1072bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1072 (by decide +kernel)
def c1073bounds : List (ℕ × ℕ) := [(11000,1669),(11100,1684),(11204,1699),(11328,1715),(11456,1734),(11604,1754),(11744,1776),(11932,1798),(12152,1827),(12368,1860),(12616,1893),(12740,1907),(12812,1918),(12900,1929),(12908,1931),(12964,1942),(13044,1952),(13144,1964),(13168,1969),(13236,1979),(13352,1993),(13480,2010),(13624,2030),(13768,2051),(13948,2073),(14124,2100),(14336,2127),(14540,2159),(14772,2188),(15004,2224),(15276,2259),(15312,2263)]
def c1073tree : CapTree := (.slab .leaf .leaf)
theorem c1073 : PaidIndex 35 1073 := by
  have sub : c1073bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps113u4.bounds)
  exact c1073tree.paid (domain := p113.wheel) (blocks := c1073bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(10644,1616),(10800,1640),(10968,1664),(11136,1690),(11340,1716),(11564,1747),(11792,1782),(12080,1817),(12296,1847),(12392,1861),(12400,1864),(12508,1879),(12628,1896),(12668,1899),(12772,1914),(12944,1936),(13128,1962),(13332,1990),(13560,2021),(13808,2055),(14076,2092),(14376,2133),(14700,2179),(14724,2183)]
def c1074tree : CapTree := (.slab .leaf .leaf)
theorem c1074 : PaidIndex 35 1074 := by
  have sub : c1074bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps113u4.bounds)
  exact c1074tree.paid (domain := p113.wheel) (blocks := c1074bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(10192,1557),(10324,1571),(10456,1592),(10616,1612),(10772,1637),(10936,1661),(11112,1686),(11304,1713),(11528,1743),(11760,1777),(11812,1783),(11900,1791),(11980,1804),(12056,1813),(12080,1817),(12188,1829),(12200,1832),(12324,1850),(12452,1869),(12572,1888),(12708,1906),(12868,1927),(13036,1951),(13216,1977),(13424,2004),(13668,2036),(13948,2073),(14156,2103)]
def c1075tree : CapTree := (.slab .leaf .leaf)
theorem c1075 : PaidIndex 35 1075 := by
  have sub : c1075bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps113u4.bounds)
  exact c1075tree.paid (domain := p113.wheel) (blocks := c1075bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(9852,1506),(9972,1525),(10100,1544),(10252,1564),(10432,1588),(10644,1616),(10844,1648),(11072,1679),(11328,1715),(11356,1718),(11428,1730),(11512,1741),(11604,1754),(11708,1768),(11728,1772),(11812,1783),(11940,1799),(12088,1819),(12264,1841),(12448,1868),(12628,1896),(12852,1924),(13092,1958),(13356,1994),(13612,2028)]
def c1076tree : CapTree := (.slab .leaf .leaf)
theorem c1076 : PaidIndex 35 1076 := by
  have sub : c1076bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps113u4.bounds)
  exact c1076tree.paid (domain := p113.wheel) (blocks := c1076bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(9436,1451),(9528,1463),(9640,1477),(9768,1494),(9920,1514),(10064,1538),(10228,1560),(10420,1585),(10632,1615),(10844,1648),(10896,1655),(10936,1661),(10980,1666),(11052,1674),(11084,1681),(11104,1685),(11160,1693),(11228,1701),(11284,1710),(11300,1712),(11380,1723),(11460,1735),(11564,1747),(11684,1763),(11772,1781),(11924,1795),(12084,1818),(12268,1842),(12456,1870),(12668,1899),(12908,1931),(13088,1957)]
def c1077tree : CapTree := (.slab .leaf .leaf)
theorem c1077 : PaidIndex 35 1077 := by
  have sub : c1077bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps113u4.bounds)
  exact c1077tree.paid (domain := p113.wheel) (blocks := c1077bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(9092,1404),(9196,1416),(9300,1432),(9424,1449),(9568,1468),(9744,1490),(9948,1518),(10144,1550),(10376,1580),(10520,1600),(10616,1612),(10644,1616),(10716,1627),(10820,1642),(10856,1651),(10912,1658),(11040,1672),(11136,1690),(11260,1706),(11400,1725),(11564,1747),(11728,1772),(11928,1796),(12184,1828),(12436,1867),(12584,1889)]
def c1078tree : CapTree := (.slab .leaf .leaf)
theorem c1078 : PaidIndex 35 1078 := by
  have sub : c1078bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps113u4.bounds)
  exact c1078tree.paid (domain := p113.wheel) (blocks := c1078bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(8752,1352),(8828,1363),(8908,1375),(8976,1387),(9060,1397),(9144,1411),(9248,1424),(9352,1440),(9484,1457),(9640,1477),(9816,1502),(9988,1529),(10068,1539),(10092,1543),(10108,1546),(10132,1549),(10152,1551),(10176,1554),(10188,1556),(10220,1559),(10276,1566),(10348,1574),(10420,1585),(10428,1587),(10444,1590),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11452,1733),(11608,1755),(11764,1779),(11952,1802),(12100,1821)]
def c1079tree : CapTree := (.slab .leaf .leaf)
theorem c1079 : PaidIndex 35 1079 := by
  have sub : c1079bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps113u4.bounds)
  exact c1079tree.paid (domain := p113.wheel) (blocks := c1079bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1079 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1056, c1056⟩,⟨1057, c1057⟩,⟨1058, c1058⟩,⟨1059, c1059⟩,⟨1060, c1060⟩,⟨1061, c1061⟩,⟨1062, c1062⟩,⟨1063, c1063⟩,⟨1064, c1064⟩,⟨1065, c1065⟩,⟨1066, c1066⟩,⟨1067, c1067⟩,⟨1068, c1068⟩,⟨1069, c1069⟩,⟨1070, c1070⟩,⟨1071, c1071⟩,⟨1072, c1072⟩,⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1080bounds : List (ℕ × ℕ) := [(8560,1325),(8684,1340),(8820,1360),(8948,1381),(9076,1401),(9240,1421),(9412,1447),(9608,1474),(9828,1504),(9880,1508),(9960,1521),(10020,1534),(10048,1535),(10092,1543),(10176,1554),(10284,1567),(10416,1584),(10568,1604),(10716,1627),(10852,1650),(11032,1671),(11204,1699),(11400,1725),(11616,1756),(11632,1758)]
def c1080tree : CapTree := (.slab .leaf .leaf)
theorem c1080 : PaidIndex 35 1080 := by
  have sub : c1080bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps113u4.bounds)
  exact c1080tree.paid (domain := p113.wheel) (blocks := c1080bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(8444,1308),(8536,1322),(8664,1337),(8796,1357),(8916,1377),(9036,1396),(9168,1415),(9328,1436),(9520,1461),(9736,1489),(9744,1490),(9792,1498),(9808,1500),(9900,1511),(9972,1525),(10056,1536),(10132,1549),(10232,1561),(10356,1576),(10476,1595),(10628,1614),(10772,1637),(10928,1659),(11088,1682),(11268,1708),(11332,1716)]
def c1081tree : CapTree := (.slab .leaf .leaf)
theorem c1081 : PaidIndex 35 1081 := by
  have sub : c1081bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps113u4.bounds)
  exact c1081tree.paid (domain := p113.wheel) (blocks := c1081bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(8116,1263),(8196,1275),(8272,1287),(8380,1299),(8496,1316),(8628,1334),(8764,1355),(8912,1376),(9072,1400),(9256,1425),(9332,1437),(9368,1442),(9412,1447),(9456,1454),(9520,1461),(9592,1471),(9668,1480),(9692,1482),(9784,1497),(9900,1511),(9988,1529),(10092,1543),(10220,1559),(10372,1579),(10548,1602),(10720,1629),(10900,1656),(11100,1684),(11184,1695)]
def c1082tree : CapTree := (.slab .leaf .leaf)
theorem c1082 : PaidIndex 35 1082 := by
  have sub : c1082bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps113u4.bounds)
  exact c1082tree.paid (domain := p113.wheel) (blocks := c1082bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(7836,1220),(7940,1235),(8040,1251),(8140,1267),(8248,1283),(8384,1300),(8532,1321),(8704,1344),(8896,1372),(8976,1387),(8992,1391),(9004,1394),(9036,1396),(9076,1401),(9084,1402),(9124,1407),(9160,1413),(9224,1420),(9288,1430),(9304,1433),(9352,1440),(9424,1449),(9520,1461),(9636,1476),(9768,1494),(9920,1514),(10064,1538),(10228,1560),(10420,1585),(10632,1615),(10756,1634)]
def c1083tree : CapTree := (.slab .leaf .leaf)
theorem c1083 : PaidIndex 35 1083 := by
  have sub : c1083bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps113u4.bounds)
  exact c1083tree.paid (domain := p113.wheel) (blocks := c1083bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(7516,1177),(7600,1186),(7692,1200),(7788,1214),(7896,1229),(8012,1246),(8124,1265),(8240,1282),(8392,1301),(8560,1325),(8664,1337),(8712,1345),(8748,1351),(8760,1353),(8820,1360),(8864,1369),(8912,1376),(8948,1381),(8964,1384),(9000,1392),(9060,1397),(9124,1407),(9204,1417),(9280,1429),(9364,1441),(9456,1454),(9568,1468),(9716,1486),(9888,1509),(10052,1535),(10232,1561),(10340,1573)]
def c1084tree : CapTree := (.slab .leaf .leaf)
theorem c1084 : PaidIndex 35 1084 := by
  have sub : c1084bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps113u4.bounds)
  exact c1084tree.paid (domain := p113.wheel) (blocks := c1084bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(7208,1136),(7256,1141),(7308,1149),(7348,1157),(7404,1163),(7492,1172),(7600,1186),(7704,1202),(7836,1220),(7972,1241),(8104,1262),(8248,1283),(8304,1290),(8328,1293),(8344,1297),(8380,1299),(8408,1305),(8412,1306),(8448,1309),(8496,1316),(8540,1323),(8612,1330),(8688,1341),(8760,1353),(8832,1364),(8908,1375),(8976,1387),(9060,1397),(9144,1411),(9248,1424),(9352,1440),(9480,1456),(9636,1476),(9812,1501),(9944,1517)]
def c1085tree : CapTree := (.slab .leaf .leaf)
theorem c1085 : PaidIndex 35 1085 := by
  have sub : c1085bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps113u4.bounds)
  exact c1085tree.paid (domain := p113.wheel) (blocks := c1085bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1085 (by decide +kernel)
def c1086bounds : List (ℕ × ℕ) := [(6980,1100),(7060,1112),(7132,1124),(7208,1136),(7300,1148),(7404,1163),(7528,1179),(7676,1199),(7844,1222),(8020,1247),(8024,1249),(8072,1256),(8120,1264),(8184,1272),(8220,1278),(8240,1282),(8284,1288),(8320,1291),(8400,1302),(8496,1316),(8616,1331),(8744,1350),(8868,1370),(8984,1389),(9124,1407),(9280,1429),(9456,1454),(9560,1467)]
def c1086tree : CapTree := (.slab .leaf .leaf)
theorem c1086 : PaidIndex 35 1086 := by
  have sub : c1086bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps113u4.bounds)
  exact c1086tree.paid (domain := p113.wheel) (blocks := c1086bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(6724,1061),(6792,1073),(6876,1084),(6960,1097),(7056,1111),(7148,1126),(7256,1141),(7352,1158),(7500,1173),(7668,1197),(7712,1204),(7776,1211),(7840,1221),(7860,1224),(7908,1231),(7972,1241),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9160,1413),(9192,1416)]
def c1087tree : CapTree := (.slab .leaf .leaf)
theorem c1087 : PaidIndex 35 1087 := by
  have sub : c1087bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps113u4.bounds)
  exact c1087tree.paid (domain := p113.wheel) (blocks := c1087bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(6624,1048),(6680,1057),(6748,1066),(6820,1077),(6892,1088),(6980,1100),(7076,1114),(7168,1129),(7264,1143),(7360,1159),(7504,1175),(7608,1188),(7652,1194),(7668,1197),(7700,1201),(7760,1209),(7828,1218),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8836,1366)]
def c1088tree : CapTree := (.slab .leaf .leaf)
theorem c1088 : PaidIndex 35 1088 := by
  have sub : c1088bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps113u4.bounds)
  exact c1088tree.paid (domain := p113.wheel) (blocks := c1088bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(6480,1026),(6556,1037),(6636,1050),(6736,1063),(6844,1079),(6948,1096),(7072,1113),(7200,1133),(7332,1154),(7392,1161),(7416,1165),(7468,1169),(7504,1175),(7516,1177),(7572,1181),(7592,1184),(7660,1196),(7728,1207),(7828,1218),(7924,1234),(8024,1249),(8124,1265),(8232,1280),(8344,1297),(8492,1315),(8668,1338),(8724,1347)]
def c1089tree : CapTree := (.slab .leaf .leaf)
theorem c1089 : PaidIndex 35 1089 := by
  have sub : c1089bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps113u4.bounds)
  exact c1089tree.paid (domain := p113.wheel) (blocks := c1089bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(6216,988),(6272,996),(6328,1005),(6400,1014),(6480,1026),(6560,1039),(6644,1052),(6744,1065),(6856,1081),(6976,1099),(7096,1118),(7156,1128),(7232,1138),(7312,1150),(7360,1159),(7380,1161),(7404,1163),(7516,1177),(7656,1195),(7700,1201),(7788,1214),(7804,1217),(7888,1228),(7920,1232),(7992,1244),(8080,1259),(8192,1274),(8324,1292),(8480,1313),(8496,1316)]
def c1090tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1090 : PaidIndex 35 1090 := by
  have sub : c1090bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps113u4.bounds)
  exact c1090tree.paid (domain := p113.wheel) (blocks := c1090bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1090 (by decide +kernel)
def c1091bounds : List (ℕ × ℕ) := [(6008,957),(6092,969),(6172,982),(6268,995),(6380,1011),(6500,1029),(6624,1048),(6760,1068),(6872,1083),(6908,1090),(6948,1096),(6988,1102),(7028,1108),(7076,1114),(7080,1115),(7100,1119),(7124,1123),(7180,1130),(7236,1139),(7300,1148),(7352,1158),(7428,1166),(7516,1177),(7636,1192),(7776,1211),(7920,1232),(8072,1256),(8172,1270)]
def c1091tree : CapTree := (.slab .leaf .leaf)
theorem c1091 : PaidIndex 35 1091 := by
  have sub : c1091bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps113u4.bounds)
  exact c1091tree.paid (domain := p113.wheel) (blocks := c1091bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(5764,922),(5824,930),(5888,940),(5964,949),(6040,963),(6120,975),(6216,988),(6312,1003),(6424,1019),(6556,1037),(6580,1043),(6588,1045),(6604,1046),(6628,1049),(6644,1052),(6668,1055),(6688,1058),(6692,1059),(6724,1061),(6760,1068),(6792,1073),(6828,1078),(6832,1078),(6876,1084),(6928,1092),(6980,1100),(7028,1108),(7084,1116),(7144,1125),(7200,1133),(7264,1143),(7324,1153),(7404,1163),(7512,1176),(7648,1193),(7788,1214),(7856,1223)]
def c1092tree : CapTree := (.slab .leaf .leaf)
theorem c1092 : PaidIndex 35 1092 := by
  have sub : c1092bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps113u4.bounds)
  exact c1092tree.paid (domain := p113.wheel) (blocks := c1092bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(5544,891),(5600,898),(5668,907),(5748,918),(5824,930),(5920,944),(6020,959),(6120,975),(6248,992),(6348,1007),(6384,1012),(6416,1017),(6448,1022),(6484,1028),(6520,1033),(6540,1034),(6560,1039),(6572,1042),(6588,1045),(6636,1050),(6688,1058),(6748,1066),(6808,1075),(6876,1084),(6948,1096),(7024,1107),(7104,1119),(7192,1132),(7284,1146),(7392,1161),(7516,1177),(7552,1181)]
def c1093tree : CapTree := (.slab .leaf .leaf)
theorem c1093 : PaidIndex 35 1093 := by
  have sub : c1093bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps113u4.bounds)
  exact c1093tree.paid (domain := p113.wheel) (blocks := c1093bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(5344,862),(5376,869),(5416,875),(5448,880),(5496,886),(5556,893),(5644,904),(5748,918),(5856,935),(5992,953),(6104,973),(6120,975),(6136,977),(6172,982),(6216,988),(6268,995),(6272,996),(6312,1003),(6324,1005),(6368,1010),(6424,1019),(6484,1028),(6556,1037),(6628,1049),(6724,1061),(6812,1076),(6908,1090),(7008,1105),(7112,1121),(7232,1138),(7264,1143)]
def c1094tree : CapTree := (.slab .leaf .leaf)
theorem c1094 : PaidIndex 35 1094 := by
  have sub : c1094bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps113u4.bounds)
  exact c1094tree.paid (domain := p113.wheel) (blocks := c1094bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1094 (by decide +kernel)
def c1095bounds : List (ℕ × ℕ) := [(5156,833),(5196,842),(5256,848),(5312,859),(5368,867),(5432,877),(5500,887),(5600,898),(5732,915),(5860,936),(5888,940),(5940,945),(5996,954),(6008,957),(6040,963),(6084,969),(6096,970),(6148,980),(6216,988),(6284,999),(6368,1010),(6452,1023),(6556,1037),(6652,1054),(6772,1069),(6892,1088),(6984,1101)]
def c1095tree : CapTree := (.slab .leaf .leaf)
theorem c1095 : PaidIndex 35 1095 := by
  have sub : c1095bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps113u4.bounds)
  exact c1095tree.paid (domain := p113.wheel) (blocks := c1095bounds) (fun c h => Caps113u4.sound c (sub h)) 35 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(4996,804),(5102,818),(5228,836),(5352,856),(5532,877),(5726,906),(5730,907),(5820,923),(5851,925),(5948,938),(6062,958),(6226,977),(6402,1003),(6570,1031),(6713,1051)]
def c1096tree : CapTree := (.slab .leaf .leaf)
theorem c1096 : PaidIndex 35 1096 := by
  have sub : c1096bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps113u1.bounds)
  exact c1096tree.paid (domain := p113.wheel) (blocks := c1096bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1096 (by decide +kernel)
def c1097bounds : List (ℕ × ℕ) := [(4800,775),(4892,787),(4980,802),(5082,816),(5192,833),(5312,851),(5466,871),(5472,873),(5558,882),(5629,892),(5664,896),(5762,913),(5880,929),(6006,948),(6172,969),(6342,995),(6454,1012)]
def c1097tree : CapTree := (.slab .leaf .leaf)
theorem c1097 : PaidIndex 35 1097 := by
  have sub : c1097bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps113u1.bounds)
  exact c1097tree.paid (domain := p113.wheel) (blocks := c1097bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(4640,749),(4720,763),(4806,777),(4908,791),(5026,808),(5150,827),(5268,843),(5292,847),(5328,853),(5396,862),(5416,864),(5472,873),(5598,886),(5726,906),(5868,927),(6020,950),(6192,974),(6206,976)]
def c1098tree : CapTree := (.slab .leaf .leaf)
theorem c1098 : PaidIndex 35 1098 := by
  have sub : c1098bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps113u1.bounds)
  exact c1098tree.paid (domain := p113.wheel) (blocks := c1098bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(4436,720),(4500,730),(4584,741),(4656,754),(4740,766),(4838,780),(4950,796),(5042,811),(5072,815),(5082,816),(5130,823),(5184,830),(5211,835),(5250,839),(5310,850),(5370,860),(5450,869),(5558,882),(5686,900),(5806,920),(5958,940),(5967,943)]
def c1099tree : CapTree := (.slab .leaf .leaf)
theorem c1099 : PaidIndex 35 1099 := by
  have sub : c1099bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps113u1.bounds)
  exact c1099tree.paid (domain := p113.wheel) (blocks := c1099bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(4314,699),(4412,715),(4504,731),(4628,746),(4742,767),(4890,786),(4956,797),(5013,808),(5026,808),(5112,819),(5192,833),(5286,846),(5376,861),(5502,876),(5670,897),(5737,910)]
def c1100tree : CapTree := (.slab .leaf .leaf)
theorem c1100 : PaidIndex 35 1100 := by
  have sub : c1100bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps113u1.bounds)
  exact c1100tree.paid (domain := p113.wheel) (blocks := c1100bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(4116,673),(4202,683),(4308,697),(4400,714),(4500,730),(4628,746),(4690,757),(4734,765),(4746,768),(4780,772),(4824,780),(4838,780),(4900,789),(4960,799),(5032,809),(5124,821),(5228,836),(5328,853),(5450,869),(5516,877)]
def c1101tree : CapTree := (.slab .leaf .leaf)
theorem c1101 : PaidIndex 35 1101 := by
  have sub : c1101bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps113u1.bounds)
  exact c1101tree.paid (domain := p113.wheel) (blocks := c1101bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(3972,649),(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5304,850)]
def c1102tree : CapTree := .leaf
theorem c1102 : PaidIndex 35 1102 := by
  have sub : c1102bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps113u1.bounds)
  exact c1102tree.paid (domain := p113.wheel) (blocks := c1102bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5136,824),(5167,828)]
def c1103tree : CapTree := .leaf
theorem c1103 : PaidIndex 35 1103 := by
  have sub : c1103bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps113u1.bounds)
  exact c1103tree.paid (domain := p113.wheel) (blocks := c1103bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1103 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩,⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩,⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩,⟨1095, c1095⟩,⟨1096, c1096⟩,⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1104bounds : List (ℕ × ℕ) := [(3786,620),(3796,623),(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5099,818)]
def c1104tree : CapTree := .leaf
theorem c1104 : PaidIndex 35 1104 := by
  have sub : c1104bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps113u1.bounds)
  exact c1104tree.paid (domain := p113.wheel) (blocks := c1104bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(3684,607),(3766,617),(3872,631),(3970,648),(4066,665),(4176,681),(4238,688),(4296,695),(4310,698),(4380,710),(4436,720),(4504,731),(4606,742),(4712,759),(4802,776),(4903,790)]
def c1105tree : CapTree := (.slab .leaf .leaf)
theorem c1105 : PaidIndex 35 1105 := by
  have sub : c1105bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps113u1.bounds)
  exact c1105tree.paid (domain := p113.wheel) (blocks := c1105bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(3546,586),(3618,595),(3684,607),(3780,618),(3894,635),(3998,654),(4020,657),(4060,664),(4104,670),(4106,671),(4133,675),(4164,678),(4238,688),(4326,700),(4400,714),(4482,727),(4580,740),(4686,756),(4714,760)]
def c1106tree : CapTree := (.slab .leaf .leaf)
theorem c1106 : PaidIndex 35 1106 := by
  have sub : c1106bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps113u1.bounds)
  exact c1106tree.paid (domain := p113.wheel) (blocks := c1106bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(3416,567),(3504,577),(3576,591),(3668,604),(3782,619),(3894,635),(3912,638),(3966,647),(3977,652),(4032,659),(4104,670),(4176,681),(4254,692),(4356,706),(4442,723),(4533,734)]
def c1107tree : CapTree := (.slab .leaf .leaf)
theorem c1107 : PaidIndex 35 1107 := by
  have sub : c1107bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps113u1.bounds)
  exact c1107tree.paid (domain := p113.wheel) (blocks := c1107bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(3288,547),(3347,556),(3416,567),(3512,579),(3618,595),(3736,613),(3792,622),(3826,627),(3878,632),(3962,646),(4036,660),(4112,672),(4208,685),(4330,701),(4358,707)]
def c1108tree : CapTree := (.slab .leaf .leaf)
theorem c1108 : PaidIndex 35 1108 := by
  have sub : c1108bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps113u1.bounds)
  exact c1108tree.paid (domain := p113.wheel) (blocks := c1108bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(3158,528),(3212,536),(3278,545),(3347,556),(3422,568),(3518,581),(3576,591),(3630,597),(3680,606),(3681,607),(3744,614),(3812,625),(3894,635),(3972,649),(4052,663),(4160,677),(4190,682)]
def c1109tree : CapTree := (.slab .leaf .leaf)
theorem c1109 : PaidIndex 35 1109 := by
  have sub : c1109bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps113u1.bounds)
  exact c1109tree.paid (domain := p113.wheel) (blocks := c1109bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1109 (by decide +kernel)
def c1110bounds : List (ℕ × ℕ) := [(3136,522),(3186,533),(3246,541),(3324,551),(3400,565),(3510,578),(3532,584),(3541,585),(3572,590),(3630,597),(3684,607),(3752,616),(3834,627),(3924,641),(4016,656),(4029,659)]
def c1110tree : CapTree := (.slab .leaf .leaf)
theorem c1110 : PaidIndex 35 1110 := by
  have sub : c1110bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps113u1.bounds)
  exact c1110tree.paid (domain := p113.wheel) (blocks := c1110bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(3066,510),(3131,520),(3186,533),(3260,542),(3336,554),(3416,567),(3438,570),(3462,575),(3496,576),(3512,579),(3558,588),(3618,595),(3674,605),(3750,615),(3834,627),(3924,641),(3977,652)]
def c1111tree : CapTree := (.slab .leaf .leaf)
theorem c1111 : PaidIndex 35 1111 := by
  have sub : c1111bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps113u1.bounds)
  exact c1111tree.paid (domain := p113.wheel) (blocks := c1111bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(2906,485),(2928,488),(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3874,632)]
def c1112tree : CapTree := .leaf
theorem c1112 : PaidIndex 35 1112 := by
  have sub : c1112bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps113u1.bounds)
  exact c1112tree.paid (domain := p113.wheel) (blocks := c1112bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3725,613)]
def c1113tree : CapTree := .leaf
theorem c1113 : PaidIndex 35 1113 := by
  have sub : c1113bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps113u1.bounds)
  exact c1113tree.paid (domain := p113.wheel) (blocks := c1113bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(2722,460),(2780,468),(2840,478),(2928,488),(3010,503),(3086,513),(3110,517),(3136,522),(3154,527),(3170,530),(3212,536),(3264,543),(3332,552),(3390,563),(3456,573),(3532,584),(3581,593)]
def c1114tree : CapTree := (.slab .leaf .leaf)
theorem c1114 : PaidIndex 35 1114 := by
  have sub : c1114bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps113u1.bounds)
  exact c1114tree.paid (domain := p113.wheel) (blocks := c1114bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1114 (by decide +kernel)
def c1115bounds : List (ℕ × ℕ) := [(2590,438),(2602,441),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3443,571)]
def c1115tree : CapTree := .leaf
theorem c1115 : PaidIndex 35 1115 := by
  have sub : c1115bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps113u1.bounds)
  exact c1115tree.paid (domain := p113.wheel) (blocks := c1115bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3311,549)]
def c1116tree : CapTree := .leaf
theorem c1116 : PaidIndex 35 1116 := by
  have sub : c1116bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps113u1.bounds)
  exact c1116tree.paid (domain := p113.wheel) (blocks := c1116bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3183,533)]
def c1117tree : CapTree := .leaf
theorem c1117 : PaidIndex 35 1117 := by
  have sub : c1117bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps113u1.bounds)
  exact c1117tree.paid (domain := p113.wheel) (blocks := c1117bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(2318,393),(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3061,510)]
def c1118tree : CapTree := .leaf
theorem c1118 : PaidIndex 35 1118 := by
  have sub : c1118bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps113u1.bounds)
  exact c1118tree.paid (domain := p113.wheel) (blocks := c1118bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1118 (by decide +kernel)
def c1119bounds : List (ℕ × ℕ) := [(2226,381),(2246,383),(2274,387),(2310,391),(2342,398),(2376,403),(2430,409),(2476,418),(2502,426),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2943,491)]
def c1119tree : CapTree := .leaf
theorem c1119 : PaidIndex 35 1119 := by
  have sub : c1119bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps113u1.bounds)
  exact c1119tree.paid (domain := p113.wheel) (blocks := c1119bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2194,377),(2202,379),(2220,380),(2246,383),(2284,388),(2322,394),(2366,401),(2410,408),(2462,416),(2496,425),(2536,431),(2590,438),(2640,447),(2694,456),(2762,465),(2830,477)]
def c1120tree : CapTree := .leaf
theorem c1120 : PaidIndex 35 1120 := by
  have sub : c1120bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps113u1.bounds)
  exact c1120tree.paid (domain := p113.wheel) (blocks := c1120bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1120 (by decide +kernel)
def c1121bounds : List (ℕ × ℕ) := [(2086,361),(2132,367),(2186,375),(2256,385),(2336,397),(2366,401),(2407,408),(2436,410),(2484,422),(2532,430),(2594,439),(2646,449),(2712,458),(2721,460)]
def c1121tree : CapTree := (.slab .leaf .leaf)
theorem c1121 : PaidIndex 35 1121 := by
  have sub : c1121bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps113u1.bounds)
  exact c1121tree.paid (domain := p113.wheel) (blocks := c1121bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(2010,350),(2050,356),(2102,363),(2168,372),(2252,384),(2284,388),(2316,393),(2342,398),(2410,408),(2483,420),(2556,433),(2616,444)]
def c1122tree : CapTree := (.slab .leaf .leaf)
theorem c1122 : PaidIndex 35 1122 := by
  have sub : c1122bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps113u1.bounds)
  exact c1122tree.paid (domain := p113.wheel) (blocks := c1122bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(1944,338),(1992,346),(2034,354),(2100,362),(2178,374),(2186,375),(2228,382),(2246,383),(2318,393),(2390,406),(2476,418),(2515,428)]
def c1123tree : CapTree := (.slab .leaf .leaf)
theorem c1123 : PaidIndex 35 1123 := by
  have sub : c1123bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps113u1.bounds)
  exact c1123tree.paid (domain := p113.wheel) (blocks := c1123bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(1892,330),(1940,337),(1988,345),(2034,354),(2100,362),(2126,366),(2144,369),(2168,372),(2220,380),(2288,389),(2366,401),(2418,409)]
def c1124tree : CapTree := (.slab .leaf .leaf)
theorem c1124 : PaidIndex 35 1124 := by
  have sub : c1124bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps113u1.bounds)
  exact c1124tree.paid (domain := p113.wheel) (blocks := c1124bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(1872,326),(1902,333),(1956,339),(2000,348),(2050,356),(2086,361),(2089,362),(2120,365),(2160,371),(2198,378),(2256,385),(2326,395),(2356,400)]
def c1125tree : CapTree := (.slab .leaf .leaf)
theorem c1125 : PaidIndex 35 1125 := by
  have sub : c1125bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps113u1.bounds)
  exact c1125tree.paid (domain := p113.wheel) (blocks := c1125bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(1784,313),(1820,318),(1854,324),(1892,330),(1940,337),(1988,345),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2036,355),(2060,357),(2062,358),(2086,361),(2120,365),(2160,371),(2198,378),(2256,385),(2325,395)]
def c1126tree : CapTree := (.slab .leaf .leaf)
theorem c1126 : PaidIndex 35 1126 := by
  have sub : c1126bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps113u1.bounds)
  exact c1126tree.paid (domain := p113.wheel) (blocks := c1126bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(1730,302),(1770,309),(1812,316),(1850,323),(1892,330),(1932,335),(1944,338),(1956,339),(1970,343),(1984,345),(1992,346),(2010,350),(2024,353),(2036,355),(2060,357),(2100,362),(2148,369),(2194,377),(2236,382)]
def c1127tree : CapTree := (.slab .leaf .leaf)
theorem c1127 : PaidIndex 35 1127 := by
  have sub : c1127bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps113u1.bounds)
  exact c1127tree.paid (domain := p113.wheel) (blocks := c1127bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1127 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩,⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩,⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩,⟨1119, c1119⟩,⟨1120, c1120⟩,⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1128bounds : List (ℕ × ℕ) := [(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1850,323),(1866,325),(1872,326),(1882,328),(1896,331),(1902,333),(1909,334),(1932,335),(1958,340),(1982,344),(2004,349),(2024,353),(2050,356),(2086,361),(2132,367),(2150,370)]
def c1128tree : CapTree := (.slab .leaf .leaf)
theorem c1128 : PaidIndex 35 1128 := by
  have sub : c1128bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps113u1.bounds)
  exact c1128tree.paid (domain := p113.wheel) (blocks := c1128bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(1590,282),(1622,286),(1662,291),(1706,299),(1760,307),(1782,312),(1806,315),(1812,316),(1824,319),(1832,322),(1837,323),(1854,324),(1882,328),(1902,333),(1936,336),(1966,342),(2000,348),(2034,354),(2067,359)]
def c1129tree : CapTree := (.slab .leaf .leaf)
theorem c1129 : PaidIndex 35 1129 := by
  have sub : c1129bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps113u1.bounds)
  exact c1129tree.paid (domain := p113.wheel) (blocks := c1129bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(1538,272),(1566,277),(1590,282),(1622,286),(1672,292),(1726,301),(1756,306),(1767,309),(1776,311),(1806,315),(1828,320),(1854,324),(1882,328),(1902,333),(1940,337),(1982,344),(1987,345)]
def c1130tree : CapTree := (.slab .leaf .leaf)
theorem c1130 : PaidIndex 35 1130 := by
  have sub : c1130bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps113u1.bounds)
  exact c1130tree.paid (domain := p113.wheel) (blocks := c1130bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(1490,260),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1812,316),(1854,324),(1896,331),(1911,334)]
def c1131tree : CapTree := .leaf
theorem c1131 : PaidIndex 35 1131 := by
  have sub : c1131bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps113u1.bounds)
  exact c1131tree.paid (domain := p113.wheel) (blocks := c1131bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(1476,257),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1837,323)]
def c1132tree : CapTree := .leaf
theorem c1132 : PaidIndex 35 1132 := by
  have sub : c1132bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps113u1.bounds)
  exact c1132tree.paid (domain := p113.wheel) (blocks := c1132bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(1442,251),(1482,258),(1526,265),(1542,273),(1562,276),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1813,317)]
def c1133tree : CapTree := .leaf
theorem c1133 : PaidIndex 35 1133 := by
  have sub : c1133bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps113u1.bounds)
  exact c1133tree.paid (domain := p113.wheel) (blocks := c1133bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1133 (by decide +kernel)
def c1134bounds : List (ℕ × ℕ) := [(1386,242),(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1767,309)]
def c1134tree : CapTree := .leaf
theorem c1134 : PaidIndex 35 1134 := by
  have sub : c1134bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps113u1.bounds)
  exact c1134tree.paid (domain := p113.wheel) (blocks := c1134bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(1340,233),(1370,240),(1410,246),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1699,298)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 35 1135 := by
  have sub : c1135bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps113u1.bounds)
  exact c1135tree.paid (domain := p113.wheel) (blocks := c1135bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(1278,224),(1314,229),(1356,236),(1392,243),(1436,250),(1482,258),(1530,266),(1552,275),(1572,279),(1590,282),(1610,285),(1633,288)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 35 1136 := by
  have sub : c1136bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps113u1.bounds)
  exact c1136tree.paid (domain := p113.wheel) (blocks := c1136bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(1232,217),(1266,222),(1304,228),(1346,235),(1386,242),(1430,249),(1476,257),(1530,266),(1552,275),(1570,279)]
def c1137tree : CapTree := .leaf
theorem c1137 : PaidIndex 35 1137 := by
  have sub : c1137bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps113u1.bounds)
  exact c1137tree.paid (domain := p113.wheel) (blocks := c1137bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(1190,209),(1218,214),(1248,219),(1284,225),(1322,231),(1362,237),(1404,245),(1456,253),(1500,262),(1510,264)]
def c1138tree : CapTree := .leaf
theorem c1138 : PaidIndex 35 1138 := by
  have sub : c1138bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps113u1.bounds)
  exact c1138tree.paid (domain := p113.wheel) (blocks := c1138bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1138 (by decide +kernel)
def c1139bounds : List (ℕ × ℕ) := [(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1452,253)]
def c1139tree : CapTree := .leaf
theorem c1139 : PaidIndex 35 1139 := by
  have sub : c1139bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps113u1.bounds)
  exact c1139tree.paid (domain := p113.wheel) (blocks := c1139bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1396,244)]
def c1140tree : CapTree := .leaf
theorem c1140 : PaidIndex 35 1140 := by
  have sub : c1140bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps113u1.bounds)
  exact c1140tree.paid (domain := p113.wheel) (blocks := c1140bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(1050,187),(1070,190),(1098,194),(1124,199),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1342,234)]
def c1141tree : CapTree := .leaf
theorem c1141 : PaidIndex 35 1141 := by
  have sub : c1141bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps113u1.bounds)
  exact c1141tree.paid (domain := p113.wheel) (blocks := c1141bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1290,227)]
def c1142tree : CapTree := .leaf
theorem c1142 : PaidIndex 35 1142 := by
  have sub : c1142bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps113u1.bounds)
  exact c1142tree.paid (domain := p113.wheel) (blocks := c1142bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1142 (by decide +kernel)
def c1143bounds : List (ℕ × ℕ) := [(976,174),(994,177),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1241,219)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 35 1143 := by
  have sub : c1143bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps113u1.bounds)
  exact c1143tree.paid (domain := p113.wheel) (blocks := c1143bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(936,168),(960,171),(980,175),(1008,179),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1193,210)]
def c1144tree : CapTree := .leaf
theorem c1144 : PaidIndex 35 1144 := by
  have sub : c1144bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps113u1.bounds)
  exact c1144tree.paid (domain := p113.wheel) (blocks := c1144bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1144 (by decide +kernel)
def c1145bounds : List (ℕ × ℕ) := [(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1147,203)]
def c1145tree : CapTree := .leaf
theorem c1145 : PaidIndex 35 1145 := by
  have sub : c1145bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps113u1.bounds)
  exact c1145tree.paid (domain := p113.wheel) (blocks := c1145bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1103,195)]
def c1146tree : CapTree := .leaf
theorem c1146 : PaidIndex 35 1146 := by
  have sub : c1146bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps113u1.bounds)
  exact c1146tree.paid (domain := p113.wheel) (blocks := c1146bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(866,157),(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1074,191)]
def c1147tree : CapTree := .leaf
theorem c1147 : PaidIndex 35 1147 := by
  have sub : c1147bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps113u1.bounds)
  exact c1147tree.paid (domain := p113.wheel) (blocks := c1147bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(838,152),(848,154),(860,156),(872,158),(890,161),(908,164),(932,167),(966,172),(998,178),(1026,184),(1061,189)]
def c1148tree : CapTree := .leaf
theorem c1148 : PaidIndex 35 1148 := by
  have sub : c1148bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps113u1.bounds)
  exact c1148tree.paid (domain := p113.wheel) (blocks := c1148bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1020,182)]
def c1149tree : CapTree := .leaf
theorem c1149 : PaidIndex 35 1149 := by
  have sub : c1149bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps113u1.bounds)
  exact c1149tree.paid (domain := p113.wheel) (blocks := c1149bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(980,175)]
def c1150tree : CapTree := .leaf
theorem c1150 : PaidIndex 35 1150 := by
  have sub : c1150bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps113u1.bounds)
  exact c1150tree.paid (domain := p113.wheel) (blocks := c1150bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(943,170)]
def c1151tree : CapTree := .leaf
theorem c1151 : PaidIndex 35 1151 := by
  have sub : c1151bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps113u1.bounds)
  exact c1151tree.paid (domain := p113.wheel) (blocks := c1151bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1151 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩,⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩,⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩,⟨1143, c1143⟩,⟨1144, c1144⟩,⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1152bounds : List (ℕ × ℕ) := [(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(906,164)]
def c1152tree : CapTree := .leaf
theorem c1152 : PaidIndex 35 1152 := by
  have sub : c1152bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps113u1.bounds)
  exact c1152tree.paid (domain := p113.wheel) (blocks := c1152bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1152 (by decide +kernel)
def c1153bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(848,154),(872,158)]
def c1153tree : CapTree := .leaf
theorem c1153 : PaidIndex 35 1153 := by
  have sub : c1153bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1153bounds.Sublist Caps113u1.bounds)
  exact c1153tree.paid (domain := p113.wheel) (blocks := c1153bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1153 (by decide +kernel)
def c1154bounds : List (ℕ × ℕ) := [(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(838,152)]
def c1154tree : CapTree := .leaf
theorem c1154 : PaidIndex 35 1154 := by
  have sub : c1154bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1154bounds.Sublist Caps113u1.bounds)
  exact c1154tree.paid (domain := p113.wheel) (blocks := c1154bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1154 (by decide +kernel)
def c1155bounds : List (ℕ × ℕ) := [(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(827,151)]
def c1155tree : CapTree := .leaf
theorem c1155 : PaidIndex 35 1155 := by
  have sub : c1155bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1155bounds.Sublist Caps113u1.bounds)
  exact c1155tree.paid (domain := p113.wheel) (blocks := c1155bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1155 (by decide +kernel)
def c1156bounds : List (ℕ × ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(806,146)]
def c1156tree : CapTree := .leaf
theorem c1156 : PaidIndex 35 1156 := by
  have sub : c1156bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1156bounds.Sublist Caps113u1.bounds)
  exact c1156tree.paid (domain := p113.wheel) (blocks := c1156bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1156 (by decide +kernel)
def c1157bounds : List (ℕ × ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(775,142)]
def c1157tree : CapTree := .leaf
theorem c1157 : PaidIndex 35 1157 := by
  have sub : c1157bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1157bounds.Sublist Caps113u1.bounds)
  exact c1157tree.paid (domain := p113.wheel) (blocks := c1157bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1157 (by decide +kernel)
def c1158bounds : List (ℕ × ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(745,137)]
def c1158tree : CapTree := .leaf
theorem c1158 : PaidIndex 35 1158 := by
  have sub : c1158bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1158bounds.Sublist Caps113u1.bounds)
  exact c1158tree.paid (domain := p113.wheel) (blocks := c1158bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1158 (by decide +kernel)
def c1159bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(716,132)]
def c1159tree : CapTree := .leaf
theorem c1159 : PaidIndex 35 1159 := by
  have sub : c1159bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1159bounds.Sublist Caps113u1.bounds)
  exact c1159tree.paid (domain := p113.wheel) (blocks := c1159bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1159 (by decide +kernel)
def c1160bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(689,128)]
def c1160tree : CapTree := .leaf
theorem c1160 : PaidIndex 35 1160 := by
  have sub : c1160bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1160bounds.Sublist Caps113u1.bounds)
  exact c1160tree.paid (domain := p113.wheel) (blocks := c1160bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1160 (by decide +kernel)
def c1161bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(662,123)]
def c1161tree : CapTree := .leaf
theorem c1161 : PaidIndex 35 1161 := by
  have sub : c1161bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1161bounds.Sublist Caps113u1.bounds)
  exact c1161tree.paid (domain := p113.wheel) (blocks := c1161bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1161 (by decide +kernel)
def c1162bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(637,118)]
def c1162tree : CapTree := .leaf
theorem c1162 : PaidIndex 35 1162 := by
  have sub : c1162bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1162bounds.Sublist Caps113u1.bounds)
  exact c1162tree.paid (domain := p113.wheel) (blocks := c1162bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1162 (by decide +kernel)
def c1163bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(524,99),(534,100),(546,102),(554,104),(564,106),(576,108),(594,110),(612,114)]
def c1163tree : CapTree := .leaf
theorem c1163 : PaidIndex 35 1163 := by
  have sub : c1163bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1163bounds.Sublist Caps113u1.bounds)
  exact c1163tree.paid (domain := p113.wheel) (blocks := c1163bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1163 (by decide +kernel)
def c1164bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(589,110)]
def c1164tree : CapTree := .leaf
theorem c1164 : PaidIndex 35 1164 := by
  have sub : c1164bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1164bounds.Sublist Caps113u1.bounds)
  exact c1164tree.paid (domain := p113.wheel) (blocks := c1164bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1164 (by decide +kernel)
def c1165bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107)]
def c1165tree : CapTree := .leaf
theorem c1165 : PaidIndex 35 1165 := by
  have sub : c1165bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1165bounds.Sublist Caps113u1.bounds)
  exact c1165tree.paid (domain := p113.wheel) (blocks := c1165bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1165 (by decide +kernel)
def c1166bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(544,102)]
def c1166tree : CapTree := .leaf
theorem c1166 : PaidIndex 35 1166 := by
  have sub : c1166bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1166bounds.Sublist Caps113u1.bounds)
  exact c1166tree.paid (domain := p113.wheel) (blocks := c1166bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1166 (by decide +kernel)
def c1167bounds : List (ℕ × ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(523,99)]
def c1167tree : CapTree := .leaf
theorem c1167 : PaidIndex 35 1167 := by
  have sub : c1167bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1167bounds.Sublist Caps113u1.bounds)
  exact c1167tree.paid (domain := p113.wheel) (blocks := c1167bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1167 (by decide +kernel)
def c1168bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(503,94)]
def c1168tree : CapTree := .leaf
theorem c1168 : PaidIndex 35 1168 := by
  have sub : c1168bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1168bounds.Sublist Caps113u1.bounds)
  exact c1168tree.paid (domain := p113.wheel) (blocks := c1168bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1168 (by decide +kernel)
def c1169bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(438,83),(446,85),(450,86),(452,87),(462,88),(476,90),(482,92),(490,93)]
def c1169tree : CapTree := .leaf
theorem c1169 : PaidIndex 35 1169 := by
  have sub : c1169bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1169bounds.Sublist Caps113u1.bounds)
  exact c1169tree.paid (domain := p113.wheel) (blocks := c1169bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1169 (by decide +kernel)
def c1170bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(484,93)]
def c1170tree : CapTree := .leaf
theorem c1170 : PaidIndex 35 1170 := by
  have sub : c1170bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1170bounds.Sublist Caps113u1.bounds)
  exact c1170tree.paid (domain := p113.wheel) (blocks := c1170bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1170 (by decide +kernel)
def c1171bounds : List (ℕ × ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(465,89)]
def c1171tree : CapTree := .leaf
theorem c1171 : PaidIndex 35 1171 := by
  have sub : c1171bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1171bounds.Sublist Caps113u1.bounds)
  exact c1171tree.paid (domain := p113.wheel) (blocks := c1171bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1171 (by decide +kernel)
def c1172bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(447,86)]
def c1172tree : CapTree := .leaf
theorem c1172 : PaidIndex 35 1172 := by
  have sub : c1172bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1172bounds.Sublist Caps113u1.bounds)
  exact c1172tree.paid (domain := p113.wheel) (blocks := c1172bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1172 (by decide +kernel)
def c1173bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(430,82)]
def c1173tree : CapTree := .leaf
theorem c1173 : PaidIndex 35 1173 := by
  have sub : c1173bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1173bounds.Sublist Caps113u1.bounds)
  exact c1173tree.paid (domain := p113.wheel) (blocks := c1173bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1173 (by decide +kernel)
def c1174bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(414,79)]
def c1174tree : CapTree := .leaf
theorem c1174 : PaidIndex 35 1174 := by
  have sub : c1174bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1174bounds.Sublist Caps113u1.bounds)
  exact c1174tree.paid (domain := p113.wheel) (blocks := c1174bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1174 (by decide +kernel)
def c1175bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77)]
def c1175tree : CapTree := .leaf
theorem c1175 : PaidIndex 35 1175 := by
  have sub : c1175bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1175bounds.Sublist Caps113u1.bounds)
  exact c1175tree.paid (domain := p113.wheel) (blocks := c1175bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1175 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1152, c1152⟩,⟨1153, c1153⟩,⟨1154, c1154⟩,⟨1155, c1155⟩,⟨1156, c1156⟩,⟨1157, c1157⟩,⟨1158, c1158⟩,⟨1159, c1159⟩,⟨1160, c1160⟩,⟨1161, c1161⟩,⟨1162, c1162⟩,⟨1163, c1163⟩,⟨1164, c1164⟩,⟨1165, c1165⟩,⟨1166, c1166⟩,⟨1167, c1167⟩,⟨1168, c1168⟩,⟨1169, c1169⟩,⟨1170, c1170⟩,⟨1171, c1171⟩,⟨1172, c1172⟩,⟨1173, c1173⟩,⟨1174, c1174⟩,⟨1175, c1175⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1176bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(382,74)]
def c1176tree : CapTree := .leaf
theorem c1176 : PaidIndex 35 1176 := by
  have sub : c1176bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1176bounds.Sublist Caps113u1.bounds)
  exact c1176tree.paid (domain := p113.wheel) (blocks := c1176bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1176 (by decide +kernel)
def c1177bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(377,72)]
def c1177tree : CapTree := .leaf
theorem c1177 : PaidIndex 35 1177 := by
  have sub : c1177bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1177bounds.Sublist Caps113u1.bounds)
  exact c1177tree.paid (domain := p113.wheel) (blocks := c1177bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1177 (by decide +kernel)
def c1178bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(368,71)]
def c1178tree : CapTree := .leaf
theorem c1178 : PaidIndex 35 1178 := by
  have sub : c1178bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1178bounds.Sublist Caps113u1.bounds)
  exact c1178tree.paid (domain := p113.wheel) (blocks := c1178bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1178 (by decide +kernel)
def c1179bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(354,68)]
def c1179tree : CapTree := .leaf
theorem c1179 : PaidIndex 35 1179 := by
  have sub : c1179bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1179bounds.Sublist Caps113u1.bounds)
  exact c1179tree.paid (domain := p113.wheel) (blocks := c1179bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1179 (by decide +kernel)
def c1180bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(340,66)]
def c1180tree : CapTree := .leaf
theorem c1180 : PaidIndex 35 1180 := by
  have sub : c1180bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1180bounds.Sublist Caps113u1.bounds)
  exact c1180tree.paid (domain := p113.wheel) (blocks := c1180bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1180 (by decide +kernel)
def c1181bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(327,64)]
def c1181tree : CapTree := .leaf
theorem c1181 : PaidIndex 35 1181 := by
  have sub : c1181bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1181bounds.Sublist Caps113u1.bounds)
  exact c1181tree.paid (domain := p113.wheel) (blocks := c1181bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1181 (by decide +kernel)
def c1182bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(314,62)]
def c1182tree : CapTree := .leaf
theorem c1182 : PaidIndex 35 1182 := by
  have sub : c1182bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1182bounds.Sublist Caps113u1.bounds)
  exact c1182tree.paid (domain := p113.wheel) (blocks := c1182bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1182 (by decide +kernel)
def c1183bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(302,60)]
def c1183tree : CapTree := .leaf
theorem c1183 : PaidIndex 35 1183 := by
  have sub : c1183bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1183bounds.Sublist Caps113u1.bounds)
  exact c1183tree.paid (domain := p113.wheel) (blocks := c1183bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1183 (by decide +kernel)
def c1184bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(291,58)]
def c1184tree : CapTree := .leaf
theorem c1184 : PaidIndex 35 1184 := by
  have sub : c1184bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1184bounds.Sublist Caps113u1.bounds)
  exact c1184tree.paid (domain := p113.wheel) (blocks := c1184bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1184 (by decide +kernel)
def c1185bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(279,57)]
def c1185tree : CapTree := .leaf
theorem c1185 : PaidIndex 35 1185 := by
  have sub : c1185bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1185bounds.Sublist Caps113u1.bounds)
  exact c1185tree.paid (domain := p113.wheel) (blocks := c1185bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1185 (by decide +kernel)
def c1186bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(269,54)]
def c1186tree : CapTree := .leaf
theorem c1186 : PaidIndex 35 1186 := by
  have sub : c1186bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1186bounds.Sublist Caps113u1.bounds)
  exact c1186tree.paid (domain := p113.wheel) (blocks := c1186bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1186 (by decide +kernel)
def c1187bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(258,52)]
def c1187tree : CapTree := .leaf
theorem c1187 : PaidIndex 35 1187 := by
  have sub : c1187bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1187bounds.Sublist Caps113u1.bounds)
  exact c1187tree.paid (domain := p113.wheel) (blocks := c1187bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1187 (by decide +kernel)
def c1188bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(248,51)]
def c1188tree : CapTree := .leaf
theorem c1188 : PaidIndex 35 1188 := by
  have sub : c1188bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1188bounds.Sublist Caps113u1.bounds)
  exact c1188tree.paid (domain := p113.wheel) (blocks := c1188bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1188 (by decide +kernel)
def c1189bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(239,48)]
def c1189tree : CapTree := .leaf
theorem c1189 : PaidIndex 35 1189 := by
  have sub : c1189bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1189bounds.Sublist Caps113u1.bounds)
  exact c1189tree.paid (domain := p113.wheel) (blocks := c1189bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1189 (by decide +kernel)
def c1190bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47)]
def c1190tree : CapTree := .leaf
theorem c1190 : PaidIndex 35 1190 := by
  have sub : c1190bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1190bounds.Sublist Caps113u1.bounds)
  exact c1190tree.paid (domain := p113.wheel) (blocks := c1190bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1190 (by decide +kernel)
def c1191bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(224,47)]
def c1191tree : CapTree := .leaf
theorem c1191 : PaidIndex 35 1191 := by
  have sub : c1191bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1191bounds.Sublist Caps113u1.bounds)
  exact c1191tree.paid (domain := p113.wheel) (blocks := c1191bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1191 (by decide +kernel)
def c1192bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(221,47)]
def c1192tree : CapTree := .leaf
theorem c1192 : PaidIndex 35 1192 := by
  have sub : c1192bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1192bounds.Sublist Caps113u1.bounds)
  exact c1192tree.paid (domain := p113.wheel) (blocks := c1192bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1192 (by decide +kernel)
def c1193bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(212,44)]
def c1193tree : CapTree := .leaf
theorem c1193 : PaidIndex 35 1193 := by
  have sub : c1193bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1193bounds.Sublist Caps113u1.bounds)
  exact c1193tree.paid (domain := p113.wheel) (blocks := c1193bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1193 (by decide +kernel)
def c1194bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(204,43)]
def c1194tree : CapTree := .leaf
theorem c1194 : PaidIndex 35 1194 := by
  have sub : c1194bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1194bounds.Sublist Caps113u1.bounds)
  exact c1194tree.paid (domain := p113.wheel) (blocks := c1194bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1194 (by decide +kernel)
def c1195bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41)]
def c1195tree : CapTree := .leaf
theorem c1195 : PaidIndex 35 1195 := by
  have sub : c1195bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1195bounds.Sublist Caps113u1.bounds)
  exact c1195tree.paid (domain := p113.wheel) (blocks := c1195bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1195 (by decide +kernel)
def c1196bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(189,41)]
def c1196tree : CapTree := .leaf
theorem c1196 : PaidIndex 35 1196 := by
  have sub : c1196bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1196bounds.Sublist Caps113u1.bounds)
  exact c1196tree.paid (domain := p113.wheel) (blocks := c1196bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1196 (by decide +kernel)
def c1197bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(182,38)]
def c1197tree : CapTree := .leaf
theorem c1197 : PaidIndex 35 1197 := by
  have sub : c1197bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1197bounds.Sublist Caps113u1.bounds)
  exact c1197tree.paid (domain := p113.wheel) (blocks := c1197bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1197 (by decide +kernel)
def c1198bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(175,37)]
def c1198tree : CapTree := .leaf
theorem c1198 : PaidIndex 35 1198 := by
  have sub : c1198bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1198bounds.Sublist Caps113u1.bounds)
  exact c1198tree.paid (domain := p113.wheel) (blocks := c1198bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1198 (by decide +kernel)
def c1199bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(172,37)]
def c1199tree : CapTree := .leaf
theorem c1199 : PaidIndex 35 1199 := by
  have sub : c1199bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1199bounds.Sublist Caps113u1.bounds)
  exact c1199tree.paid (domain := p113.wheel) (blocks := c1199bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1199 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1176, c1176⟩,⟨1177, c1177⟩,⟨1178, c1178⟩,⟨1179, c1179⟩,⟨1180, c1180⟩,⟨1181, c1181⟩,⟨1182, c1182⟩,⟨1183, c1183⟩,⟨1184, c1184⟩,⟨1185, c1185⟩,⟨1186, c1186⟩,⟨1187, c1187⟩,⟨1188, c1188⟩,⟨1189, c1189⟩,⟨1190, c1190⟩,⟨1191, c1191⟩,⟨1192, c1192⟩,⟨1193, c1193⟩,⟨1194, c1194⟩,⟨1195, c1195⟩,⟨1196, c1196⟩,⟨1197, c1197⟩,⟨1198, c1198⟩,⟨1199, c1199⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow35Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1200bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36)]
def c1200tree : CapTree := .leaf
theorem c1200 : PaidIndex 35 1200 := by
  have sub : c1200bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1200bounds.Sublist Caps113u1.bounds)
  exact c1200tree.paid (domain := p113.wheel) (blocks := c1200bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1200 (by decide +kernel)
def c1201bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(161,35)]
def c1201tree : CapTree := .leaf
theorem c1201 : PaidIndex 35 1201 := by
  have sub : c1201bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1201bounds.Sublist Caps113u1.bounds)
  exact c1201tree.paid (domain := p113.wheel) (blocks := c1201bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1201 (by decide +kernel)
def c1202bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(155,33)]
def c1202tree : CapTree := .leaf
theorem c1202 : PaidIndex 35 1202 := by
  have sub : c1202bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1202bounds.Sublist Caps113u1.bounds)
  exact c1202tree.paid (domain := p113.wheel) (blocks := c1202bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1202 (by decide +kernel)
def c1203bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(149,32)]
def c1203tree : CapTree := .leaf
theorem c1203 : PaidIndex 35 1203 := by
  have sub : c1203bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1203bounds.Sublist Caps113u1.bounds)
  exact c1203tree.paid (domain := p113.wheel) (blocks := c1203bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1203 (by decide +kernel)
def c1204bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(144,31)]
def c1204tree : CapTree := .leaf
theorem c1204 : PaidIndex 35 1204 := by
  have sub : c1204bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1204bounds.Sublist Caps113u1.bounds)
  exact c1204tree.paid (domain := p113.wheel) (blocks := c1204bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1204 (by decide +kernel)
def c1205bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(138,30)]
def c1205tree : CapTree := .leaf
theorem c1205 : PaidIndex 35 1205 := by
  have sub : c1205bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1205bounds.Sublist Caps113u1.bounds)
  exact c1205tree.paid (domain := p113.wheel) (blocks := c1205bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1205 (by decide +kernel)
def c1206bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(133,29)]
def c1206tree : CapTree := .leaf
theorem c1206 : PaidIndex 35 1206 := by
  have sub : c1206bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1206bounds.Sublist Caps113u1.bounds)
  exact c1206tree.paid (domain := p113.wheel) (blocks := c1206bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1206 (by decide +kernel)
def c1207bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(128,28)]
def c1207tree : CapTree := .leaf
theorem c1207 : PaidIndex 35 1207 := by
  have sub : c1207bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1207bounds.Sublist Caps113u1.bounds)
  exact c1207tree.paid (domain := p113.wheel) (blocks := c1207bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1207 (by decide +kernel)
def c1208bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(123,27)]
def c1208tree : CapTree := .leaf
theorem c1208 : PaidIndex 35 1208 := by
  have sub : c1208bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1208bounds.Sublist Caps113u1.bounds)
  exact c1208tree.paid (domain := p113.wheel) (blocks := c1208bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1208 (by decide +kernel)
def c1209bounds : List (ℕ × ℕ) := [(100,23),(110,24),(118,26)]
def c1209tree : CapTree := .leaf
theorem c1209 : PaidIndex 35 1209 := by
  have sub : c1209bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1209bounds.Sublist Caps113u1.bounds)
  exact c1209tree.paid (domain := p113.wheel) (blocks := c1209bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1209 (by decide +kernel)
def c1210bounds : List (ℕ × ℕ) := [(100,23),(110,24),(114,25)]
def c1210tree : CapTree := .leaf
theorem c1210 : PaidIndex 35 1210 := by
  have sub : c1210bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1210bounds.Sublist Caps113u1.bounds)
  exact c1210tree.paid (domain := p113.wheel) (blocks := c1210bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1210 (by decide +kernel)
def c1211bounds : List (ℕ × ℕ) := [(94,22),(100,23),(109,24)]
def c1211tree : CapTree := .leaf
theorem c1211 : PaidIndex 35 1211 := by
  have sub : c1211bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1211bounds.Sublist Caps113u1.bounds)
  exact c1211tree.paid (domain := p113.wheel) (blocks := c1211bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1211 (by decide +kernel)
def c1212bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(105,24)]
def c1212tree : CapTree := .leaf
theorem c1212 : PaidIndex 35 1212 := by
  have sub : c1212bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1212bounds.Sublist Caps113u1.bounds)
  exact c1212tree.paid (domain := p113.wheel) (blocks := c1212bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1212 (by decide +kernel)
def c1213bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(102,24)]
def c1213tree : CapTree := .leaf
theorem c1213 : PaidIndex 35 1213 := by
  have sub : c1213bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1213bounds.Sublist Caps113u1.bounds)
  exact c1213tree.paid (domain := p113.wheel) (blocks := c1213bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1213 (by decide +kernel)
def c1214bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(101,24)]
def c1214tree : CapTree := .leaf
theorem c1214 : PaidIndex 35 1214 := by
  have sub : c1214bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1214bounds.Sublist Caps113u1.bounds)
  exact c1214tree.paid (domain := p113.wheel) (blocks := c1214bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1214 (by decide +kernel)
def c1272bounds : List (ℕ × ℕ) := [(12,4),(13,5)]
def c1272tree : CapTree := (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf))) (.slab .leaf (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf))))
theorem c1272 : PaidIndex 35 1272 := by
  have sub : c1272bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1272bounds.Sublist Caps113u1.bounds)
  exact c1272tree.paid (domain := p113.wheel) (blocks := c1272bounds) (fun c h => Caps113u1.sound c (sub h)) 35 1272 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 35 j } := [⟨1200, c1200⟩,⟨1201, c1201⟩,⟨1202, c1202⟩,⟨1203, c1203⟩,⟨1204, c1204⟩,⟨1205, c1205⟩,⟨1206, c1206⟩,⟨1207, c1207⟩,⟨1208, c1208⟩,⟨1209, c1209⟩,⟨1210, c1210⟩,⟨1211, c1211⟩,⟨1212, c1212⟩,⟨1213, c1213⟩,⟨1214, c1214⟩,⟨1272, c1272⟩]
def batch : PaidBatch 35 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 16 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow35Part07

namespace LegendreP2.Proofs.H25.Wheel35
def batch : PaidBatch 35 := LayerRow35.batch |>.merge WheelTables.WheelRow35Part00.batch |>.merge WheelTables.WheelRow35Part01.batch |>.merge WheelTables.WheelRow35Part02.batch |>.merge WheelTables.WheelRow35Part03.batch |>.merge WheelTables.WheelRow35Part04.batch |>.merge WheelTables.WheelRow35Part05.batch |>.merge WheelTables.WheelRow35Part06.batch |>.merge WheelTables.WheelRow35Part07.batch
def slots : List ℕ := [1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1272, 1273, 1281, 1282, 1283, 1284, 1291, 1292]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 35 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 191 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel35
