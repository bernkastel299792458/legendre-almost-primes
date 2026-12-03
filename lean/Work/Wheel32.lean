import CapsGroup113
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c971bounds : List (ℕ × ℕ) := [(41685,5877),(42000,5914),(42390,5962),(42810,6017),(43230,6074),(43755,6136),(44325,6209),(44955,6290),(45675,6380),(46500,6483),(47340,6600),(48240,6718),(49215,6848),(50130,6970),(50280,6984),(50340,6988),(50595,7017),(50850,7051),(51210,7089),(51600,7138),(51615,7139),(51810,7162),(52035,7196),(52545,7254),(52980,7323),(53460,7384),(53970,7453),(54525,7523),(55140,7600),(55815,7688),(56670,7782),(57585,7901),(58590,8029),(59715,8169),(60945,8325),(62430,8497),(62625,8530)]
def c971tree : CapTree := (.slab .leaf .leaf)
theorem c971 : PaidIndex 32 971 := by
  have sub : c971bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c971bounds.Sublist Caps113u15.bounds)
  exact c971tree.paid (domain := p113.wheel) (blocks := c971bounds) (fun c h => Caps113u15.sound c (sub h)) 32 971 (by decide +kernel)
def c972bounds : List (ℕ × ℕ) := [(40305,5683),(40635,5728),(40980,5777),(41400,5826),(41760,5885),(42150,5934),(42600,5992),(43110,6056),(43620,6127),(44280,6201),(44970,6293),(45750,6392),(46650,6502),(47535,6630),(48420,6739),(48555,6758),(48570,6761),(48690,6781),(48810,6795),(48900,6813),(49050,6827),(49215,6848),(49440,6872),(49665,6902),(49890,6934),(50010,6948),(50100,6966),(50400,6993),(50775,7036),(51210,7089),(51705,7149),(52290,7219),(52845,7299),(53400,7374),(53985,7456),(54630,7537),(55395,7626),(56205,7734),(57135,7846),(58230,7976),(59415,8130),(60405,8262)]
def c972tree : CapTree := (.slab .leaf .leaf)
theorem c972 : PaidIndex 32 972 := by
  have sub : c972bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c972bounds.Sublist Caps113u15.bounds)
  exact c972tree.paid (domain := p113.wheel) (blocks := c972bounds) (fun c h => Caps113u15.sound c (sub h)) 32 972 (by decide +kernel)
def c973bounds : List (ℕ × ℕ) := [(38850,5496),(39090,5533),(39300,5565),(39660,5597),(40065,5646),(40440,5705),(40830,5756),(41250,5814),(41670,5873),(42150,5934),(42690,6002),(43245,6079),(43950,6157),(44700,6257),(45480,6363),(46380,6476),(46710,6516),(46860,6534),(47040,6552),(47235,6580),(47355,6605),(47370,6607),(47520,6626),(47700,6647),(47880,6670),(48090,6695),(48270,6724),(48330,6727),(48555,6758),(48780,6788),(48960,6821),(49215,6848),(49500,6881),(49830,6922),(50130,6970),(50565,7011),(51090,7073),(51690,7145),(52350,7230),(52980,7323),(53670,7411),(54345,7506),(55140,7600),(56010,7713),(57030,7832),(58230,7976),(58275,7987)]
def c973tree : CapTree := (.slab .leaf .leaf)
theorem c973 : PaidIndex 32 973 := by
  have sub : c973bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c973bounds.Sublist Caps113u15.bounds)
  exact c973tree.paid (domain := p113.wheel) (blocks := c973bounds) (fun c h => Caps113u15.sound c (sub h)) 32 973 (by decide +kernel)
def c974bounds : List (ℕ × ℕ) := [(37470,5322),(37680,5345),(37890,5376),(38100,5404),(38370,5434),(38655,5474),(38940,5513),(39225,5555),(39660,5597),(40125,5659),(40620,5723),(41115,5796),(41625,5864),(42210,5938),(42855,6023),(43530,6114),(44325,6209),(45000,6299),(45045,6305),(45075,6310),(45150,6315),(45195,6324),(45210,6326),(45285,6334),(45360,6343),(45450,6356),(45570,6369),(45705,6386),(45900,6405),(46080,6429),(46245,6448),(46290,6457),(46530,6487),(46590,6495),(46755,6519),(47040,6552),(47280,6591),(47505,6624),(47775,6656),(48090,6695),(48420,6739),(48750,6785),(49065,6830),(49470,6876),(49875,6931),(50340,6988),(50850,7051),(51510,7124),(52215,7216),(52950,7317),(53700,7417),(54525,7523),(55470,7640),(56205,7734)]
def c974tree : CapTree := (.slab .leaf .leaf)
theorem c974 : PaidIndex 32 974 := by
  have sub : c974bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c974bounds.Sublist Caps113u15.bounds)
  exact c974tree.paid (domain := p113.wheel) (blocks := c974bounds) (fun c h => Caps113u15.sound c (sub h)) 32 974 (by decide +kernel)
def c975bounds : List (ℕ × ℕ) := [(36610,5150),(37240,5231),(37980,5324),(38800,5429),(39660,5546),(40640,5670),(41730,5809),(42950,5964),(43970,6094),(44310,6140),(44590,6173),(44970,6224),(45260,6259),(45960,6354),(46780,6452),(47670,6566),(48640,6693),(49700,6829),(50870,6978),(52150,7141),(53630,7322),(54220,7399)]
def c975tree : CapTree := (.slab .leaf .leaf)
theorem c975 : PaidIndex 32 975 := by
  have sub : c975bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c975bounds.Sublist Caps113u10.bounds)
  exact c975tree.paid (domain := p113.wheel) (blocks := c975bounds) (fun c h => Caps113u10.sound c (sub h)) 32 975 (by decide +kernel)
def c976bounds : List (ℕ × ℕ) := [(35350,4985),(35920,5065),(36590,5146),(37330,5242),(38120,5349),(39000,5461),(39970,5587),(41100,5726),(42300,5888),(42390,5896),(42950,5964),(43410,6028),(43580,6043),(44260,6133),(45000,6228),(45820,6332),(46760,6448),(47800,6579),(48910,6727),(50090,6882),(51440,7049),(52300,7152)]
def c976tree : CapTree := (.slab .leaf .leaf)
theorem c976 : PaidIndex 32 976 := by
  have sub : c976bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c976bounds.Sublist Caps113u10.bounds)
  exact c976tree.paid (domain := p113.wheel) (blocks := c976bounds) (fun c h => Caps113u10.sound c (sub h)) 32 976 (by decide +kernel)
def c977bounds : List (ℕ × ℕ) := [(34110,4820),(34650,4889),(35230,4968),(35810,5052),(36450,5136),(37180,5227),(38010,5330),(38940,5449),(39940,5584),(40800,5694),(41100,5726),(41240,5747),(41730,5809),(41900,5822),(42230,5878),(42820,5949),(43470,6032),(44170,6123),(44960,6222),(45820,6332),(46810,6454),(47910,6594),(49080,6747),(50340,6912),(50440,6925)]
def c977tree : CapTree := (.slab .leaf .leaf)
theorem c977 : PaidIndex 32 977 := by
  have sub : c977bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c977bounds.Sublist Caps113u10.bounds)
  exact c977tree.paid (domain := p113.wheel) (blocks := c977bounds) (fun c h => Caps113u10.sound c (sub h)) 32 977 (by decide +kernel)
def c978bounds : List (ℕ × ℕ) := [(33220,4709),(33690,4763),(34210,4831),(34790,4906),(35380,4990),(35990,5075),(36720,5161),(37530,5266),(38440,5384),(39440,5514),(39820,5564),(40180,5610),(40440,5646),(40560,5660),(41020,5715),(41520,5779),(42060,5848),(42610,5926),(43200,6003),(43920,6086),(44680,6188),(45450,6292),(46370,6404),(47380,6533),(48520,6675),(48660,6698)]
def c978tree : CapTree := (.slab .leaf .leaf)
theorem c978 : PaidIndex 32 978 := by
  have sub : c978bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c978bounds.Sublist Caps113u10.bounds)
  exact c978tree.paid (domain := p113.wheel) (blocks := c978bounds) (fun c h => Caps113u10.sound c (sub h)) 32 978 (by decide +kernel)
def c979bounds : List (ℕ × ℕ) := [(32830,4662),(33260,4715),(33760,4778),(34300,4850),(34920,4926),(35560,5016),(36230,5108),(37030,5205),(37930,5320),(38940,5449),(39370,5506),(39500,5522),(39710,5555),(40100,5603),(40530,5655),(41040,5717),(41580,5789),(42180,5867),(42840,5951),(43590,6045),(44370,6148),(45260,6259),(46250,6386),(47320,6526),(47500,6547)]
def c979tree : CapTree := (.slab .leaf .leaf)
theorem c979 : PaidIndex 32 979 := by
  have sub : c979bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c979bounds.Sublist Caps113u10.bounds)
  exact c979tree.paid (domain := p113.wheel) (blocks := c979bounds) (fun c h => Caps113u10.sound c (sub h)) 32 979 (by decide +kernel)
def c980bounds : List (ℕ × ℕ) := [(31680,4513),(32080,4563),(32520,4619),(33010,4684),(33580,4753),(34230,4836),(34930,4929),(35640,5031),(36440,5133),(37350,5246),(38000,5329),(38360,5374),(38380,5378),(38790,5426),(39030,5467),(39220,5486),(39660,5546),(40180,5610),(40740,5683),(41350,5763),(42060,5848),(42820,5949),(43640,6056),(44590,6173),(45650,6307),(46830,6456),(46940,6473)]
def c980tree : CapTree := (.slab .leaf .leaf)
theorem c980 : PaidIndex 32 980 := by
  have sub : c980bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c980bounds.Sublist Caps113u10.bounds)
  exact c980tree.paid (domain := p113.wheel) (blocks := c980bounds) (fun c h => Caps113u10.sound c (sub h)) 32 980 (by decide +kernel)
def c981bounds : List (ℕ × ℕ) := [(30620,4369),(30980,4417),(31400,4468),(31820,4530),(32310,4591),(32830,4662),(33410,4736),(34110,4820),(34890,4920),(35670,5034),(36590,5146),(36630,5152),(36960,5191),(37280,5237),(37630,5278),(37650,5282),(37680,5288),(38030,5335),(38480,5389),(38950,5453),(39460,5519),(40000,5592),(40620,5668),(41290,5756),(42070,5851),(42930,5962),(43840,6083),(44900,6212),(45270,6262)]
def c981tree : CapTree := (.slab .leaf .leaf)
theorem c981 : PaidIndex 32 981 := by
  have sub : c981bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c981bounds.Sublist Caps113u10.bounds)
  exact c981tree.paid (domain := p113.wheel) (blocks := c981bounds) (fun c h => Caps113u10.sound c (sub h)) 32 981 (by decide +kernel)
def c982bounds : List (ℕ × ℕ) := [(29470,4226),(29770,4258),(30110,4303),(30460,4351),(30870,4402),(31350,4462),(31820,4530),(32350,4598),(32950,4674),(33640,4761),(34410,4861),(35270,4973),(35310,4980),(35540,5012),(35770,5044),(36000,5077),(36150,5097),(36240,5110),(36370,5123),(36580,5144),(36960,5191),(37350,5246),(37800,5301),(38300,5366),(38850,5437),(39440,5514),(40070,5598),(40750,5687),(41540,5783),(42400,5897),(43350,6018),(43670,6062)]
def c982tree : CapTree := (.slab .leaf .leaf)
theorem c982 : PaidIndex 32 982 := by
  have sub : c982bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c982bounds.Sublist Caps113u10.bounds)
  exact c982tree.paid (domain := p113.wheel) (blocks := c982bounds) (fun c h => Caps113u10.sound c (sub h)) 32 982 (by decide +kernel)
def c983bounds : List (ℕ × ℕ) := [(28470,4092),(28690,4123),(28940,4157),(29250,4192),(29550,4236),(29930,4281),(30310,4334),(30800,4392),(31360,4463),(31900,4543),(32530,4622),(33250,4713),(34100,4818),(34110,4820),(34350,4854),(34630,4888),(34920,4926),(35040,4939),(35100,4948),(35230,4968),(35550,5013),(35840,5058),(36160,5099),(36590,5146),(37080,5207),(37620,5277),(38140,5352),(38790,5426),(39460,5519),(40200,5613),(41070,5721),(42030,5844),(42130,5862)]
def c983tree : CapTree := (.slab .leaf .leaf)
theorem c983 : PaidIndex 32 983 := by
  have sub : c983bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c983bounds.Sublist Caps113u10.bounds)
  exact c983tree.paid (domain := p113.wheel) (blocks := c983bounds) (fun c h => Caps113u10.sound c (sub h)) 32 983 (by decide +kernel)
def c984bounds : List (ℕ × ℕ) := [(27500,3964),(27760,3997),(28020,4032),(28350,4071),(28670,4120),(29020,4167),(29410,4218),(29850,4272),(30330,4338),(30890,4407),(31510,4489),(32220,4579),(32900,4666),(33000,4681),(33110,4696),(33330,4725),(33600,4756),(33880,4789),(33940,4796),(34270,4844),(34650,4889),(35070,4945),(35460,5004),(35850,5060),(36320,5117),(36870,5183),(37490,5263),(38130,5350),(38890,5443),(39690,5550),(40600,5664),(40630,5669)]
def c984tree : CapTree := (.slab .leaf .leaf)
theorem c984 : PaidIndex 32 984 := by
  have sub : c984bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c984bounds.Sublist Caps113u10.bounds)
  exact c984tree.paid (domain := p113.wheel) (blocks := c984bounds) (fun c h => Caps113u10.sound c (sub h)) 32 984 (by decide +kernel)
def c985bounds : List (ℕ × ℕ) := [(26610,3837),(26870,3875),(27140,3913),(27410,3951),(27720,3991),(28080,4036),(28440,4087),(28820,4140),(29280,4196),(29790,4262),(30330,4338),(30980,4417),(31670,4512),(31680,4513),(31820,4530),(32020,4551),(32220,4579),(32410,4608),(32450,4612),(32610,4636),(32700,4645),(32890,4664),(33180,4701),(33460,4745),(33870,4786),(34270,4844),(34740,4901),(35230,4968),(35730,5039),(36290,5111),(36960,5191),(37670,5287),(38460,5387),(39200,5484)]
def c985tree : CapTree := (.slab .leaf .leaf)
theorem c985 : PaidIndex 32 985 := by
  have sub : c985bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c985bounds.Sublist Caps113u10.bounds)
  exact c985tree.paid (domain := p113.wheel) (blocks := c985bounds) (fun c h => Caps113u10.sound c (sub h)) 32 985 (by decide +kernel)
def c986bounds : List (ℕ × ℕ) := [(26290,3795),(26570,3831),(26840,3871),(27120,3910),(27410,3951),(27720,3991),(28100,4040),(28500,4095),(28920,4152),(29380,4214),(29940,4282),(30560,4363),(31250,4454),(31360,4463),(31510,4489),(31560,4497),(31660,4510),(31820,4530),(32040,4554),(32280,4586),(32520,4619),(32740,4654),(33020,4685),(33330,4725),(33730,4771),(34140,4827),(34620,4885),(35130,4953),(35620,5028),(36150,5097),(36800,5174),(37530,5266),(37810,5303)]
def c986tree : CapTree := (.slab .leaf .leaf)
theorem c986 : PaidIndex 32 986 := by
  have sub : c986bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c986bounds.Sublist Caps113u10.bounds)
  exact c986tree.paid (domain := p113.wheel) (blocks := c986bounds) (fun c h => Caps113u10.sound c (sub h)) 32 986 (by decide +kernel)
def c987bounds : List (ℕ × ℕ) := [(25620,3712),(25810,3736),(26010,3763),(26280,3793),(26580,3833),(26880,3876),(27200,3920),(27520,3967),(27860,4012),(28290,4063),(28710,4126),(29190,4184),(29750,4256),(30340,4339),(30560,4363),(30660,4376),(30800,4392),(30910,4412),(31050,4425),(31090,4427),(31190,4443),(31250,4454),(31460,4477),(31640,4506),(31820,4530),(32060,4558),(32310,4591),(32560,4628),(32890,4664),(33240,4712),(33640,4761),(34100,4818),(34620,4885),(35160,4957),(35720,5037),(36320,5117),(37010,5203),(37360,5249)]
def c987tree : CapTree := (.slab .leaf .leaf)
theorem c987 : PaidIndex 32 987 := by
  have sub : c987bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c987bounds.Sublist Caps113u10.bounds)
  exact c987tree.paid (domain := p113.wheel) (blocks := c987bounds) (fun c h => Caps113u10.sound c (sub h)) 32 987 (by decide +kernel)
def c988bounds : List (ℕ × ℕ) := [(24840,3601),(25050,3638),(25280,3670),(25560,3703),(25890,3743),(26280,3793),(26710,3849),(27140,3913),(27600,3974),(28140,4043),(28690,4123),(29310,4201),(29520,4231),(29700,4247),(29850,4272),(30000,4292),(30040,4295),(30240,4322),(30460,4351),(30470,4353),(30720,4382),(30990,4419),(31290,4459),(31590,4502),(31920,4545),(32310,4591),(32720,4649),(33210,4706),(33760,4778),(34370,4858),(35070,4945),(35780,5046),(36470,5140)]
def c988tree : CapTree := (.slab .leaf .leaf)
theorem c988 : PaidIndex 32 988 := by
  have sub : c988bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c988bounds.Sublist Caps113u10.bounds)
  exact c988tree.paid (domain := p113.wheel) (blocks := c988bounds) (fun c h => Caps113u10.sound c (sub h)) 32 988 (by decide +kernel)
def c989bounds : List (ℕ × ℕ) := [(23890,3481),(24090,3503),(24290,3533),(24530,3562),(24760,3597),(25020,3632),(25280,3670),(25580,3707),(25920,3751),(26330,3801),(26800,3862),(27240,3929),(27750,3996),(28340,4070),(28440,4087),(28520,4097),(28590,4108),(28650,4117),(28740,4127),(28820,4140),(28920,4152),(28940,4157),(29010,4164),(29120,4179),(29260,4194),(29380,4214),(29410,4218),(29530,4232),(29730,4254),(29940,4282),(30170,4312),(30420,4346),(30720,4382),(31050,4425),(31420,4472),(31800,4527),(32220,4579),(32680,4641),(33210,4706),(33860,4784),(34560,4877),(35180,4961)]
def c989tree : CapTree := (.slab .leaf .leaf)
theorem c989 : PaidIndex 32 989 := by
  have sub : c989bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c989bounds.Sublist Caps113u10.bounds)
  exact c989tree.paid (domain := p113.wheel) (blocks := c989bounds) (fun c h => Caps113u10.sound c (sub h)) 32 989 (by decide +kernel)
def c990bounds : List (ℕ × ℕ) := [(23100,3371),(23310,3397),(23570,3429),(23810,3468),(24090,3503),(24390,3541),(24720,3589),(25040,3636),(25390,3684),(25810,3736),(26310,3798),(26840,3871),(27390,3947),(27470,3958),(27570,3970),(27650,3984),(27750,3996),(27850,4010),(27990,4025),(28000,4028),(28150,4045),(28320,4067),(28380,4076),(28470,4092),(28630,4113),(28790,4136),(28950,4158),(29190,4184),(29410,4218),(29700,4247),(30000,4292),(30310,4334),(30710,4380),(31160,4438),(31590,4502),(32090,4565),(32610,4636),(33250,4713),(33930,4796)]
def c990tree : CapTree := (.slab .leaf .leaf)
theorem c990 : PaidIndex 32 990 := by
  have sub : c990bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c990bounds.Sublist Caps113u10.bounds)
  exact c990tree.paid (domain := p113.wheel) (blocks := c990bounds) (fun c h => Caps113u10.sound c (sub h)) 32 990 (by decide +kernel)
def c991bounds : List (ℕ × ℕ) := [(22290,3264),(22420,3287),(22590,3306),(22810,3331),(23050,3363),(23310,3397),(23590,3434),(23880,3479),(24230,3521),(24620,3573),(24990,3631),(25410,3685),(25900,3747),(26460,3817),(26550,3828),(26690,3845),(26810,3864),(26940,3883),(27070,3901),(27200,3920),(27310,3940),(27400,3950),(27430,3954),(27590,3973),(27750,3996),(27910,4018),(28110,4042),(28350,4071),(28580,4106),(28810,4138),(29050,4173),(29340,4208),(29700,4247),(30100,4301),(30510,4359),(30990,4419),(31510,4489),(32080,4563),(32700,4645),(32730,4651)]
def c991tree : CapTree := (.slab .leaf .leaf)
theorem c991 : PaidIndex 32 991 := by
  have sub : c991bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c991bounds.Sublist Caps113u10.bounds)
  exact c991tree.paid (domain := p113.wheel) (blocks := c991bounds) (fun c h => Caps113u10.sound c (sub h)) 32 991 (by decide +kernel)
def c992bounds : List (ℕ × ℕ) := [(21530,3160),(21690,3183),(21870,3206),(22050,3231),(22260,3257),(22450,3290),(22710,3319),(22980,3357),(23310,3397),(23670,3446),(24030,3499),(24450,3552),(24900,3614),(25360,3681),(25570,3705),(25620,3712),(25680,3718),(25740,3728),(25810,3736),(25900,3747),(25910,3749),(25970,3759),(26060,3770),(26150,3783),(26300,3797),(26440,3814),(26460,3817),(26670,3842),(26840,3871),(27040,3897),(27220,3925),(27410,3951),(27620,3978),(27850,4010),(28140,4043),(28420,4083),(28710,4126),(29020,4167),(29370,4213),(29790,4262),(30240,4322),(30780,4389),(31400,4468),(31570,4500)]
def c992tree : CapTree := (.slab .leaf .leaf)
theorem c992 : PaidIndex 32 992 := by
  have sub : c992bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c992bounds.Sublist Caps113u10.bounds)
  exact c992tree.paid (domain := p113.wheel) (blocks := c992bounds) (fun c h => Caps113u10.sound c (sub h)) 32 992 (by decide +kernel)
def c993bounds : List (ℕ × ℕ) := [(20800,3059),(20970,3080),(21180,3105),(21360,3135),(21540,3162),(21720,3189),(21910,3215),(22140,3243),(22380,3277),(22680,3313),(23010,3358),(23350,3406),(23720,3457),(24160,3512),(24630,3575),(24670,3582),(24710,3587),(24750,3594),(24800,3599),(24870,3606),(24900,3614),(24920,3620),(24930,3622),(24940,3626),(24960,3627),(24970,3629),(24990,3631),(25030,3634),(25060,3640),(25120,3644),(25130,3646),(25170,3652),(25230,3660),(25270,3668),(25310,3674),(25360,3681),(25430,3688),(25520,3698),(25540,3698),(25620,3712),(25710,3725),(25870,3739),(25990,3762),(26110,3778),(26300,3797),(26500,3824),(26730,3852),(26950,3886),(27180,3917),(27420,3953),(27670,3988),(27980,4024),(28320,4067),(28650,4117),(29020,4167),(29420,4220),(29880,4279),(30400,4344),(30450,4349)]
def c993tree : CapTree := (.slab .leaf .leaf)
theorem c993 : PaidIndex 32 993 := by
  have sub : c993bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c993bounds.Sublist Caps113u10.bounds)
  exact c993tree.paid (domain := p113.wheel) (blocks := c993bounds) (fun c h => Caps113u10.sound c (sub h)) 32 993 (by decide +kernel)
def c994bounds : List (ℕ × ℕ) := [(20050,2960),(20170,2974),(20290,2993),(20410,3011),(20550,3029),(20720,3048),(20880,3074),(21120,3098),(21350,3133),(21570,3168),(21810,3201),(22080,3236),(22370,3275),(22710,3319),(23080,3370),(23530,3424),(24000,3492),(24010,3495),(24280,3531),(24520,3560),(24580,3570),(24640,3578),(24900,3614),(25230,3660),(25590,3709),(26010,3763),(26140,3781),(26420,3810),(26500,3824),(26710,3849),(26900,3882),(26990,3892),(27270,3933),(27600,3974),(27970,4022),(28380,4076),(28790,4136),(29280,4196),(29380,4214)]
def c994tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c994 : PaidIndex 32 994 := by
  have sub : c994bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c994bounds.Sublist Caps113u10.bounds)
  exact c994tree.paid (domain := p113.wheel) (blocks := c994bounds) (fun c h => Caps113u10.sound c (sub h)) 32 994 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨971, c971⟩,⟨972, c972⟩,⟨973, c973⟩,⟨974, c974⟩,⟨975, c975⟩,⟨976, c976⟩,⟨977, c977⟩,⟨978, c978⟩,⟨979, c979⟩,⟨980, c980⟩,⟨981, c981⟩,⟨982, c982⟩,⟨983, c983⟩,⟨984, c984⟩,⟨985, c985⟩,⟨986, c986⟩,⟨987, c987⟩,⟨988, c988⟩,⟨989, c989⟩,⟨990, c990⟩,⟨991, c991⟩,⟨992, c992⟩,⟨993, c993⟩,⟨994, c994⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c995bounds : List (ℕ × ℕ) := [(19300,2861),(19360,2866),(19440,2875),(19550,2887),(19640,2903),(19740,2916),(19840,2931),(19950,2946),(20070,2963),(20200,2980),(20310,2998),(20440,3016),(20600,3035),(20800,3059),(21000,3086),(21260,3118),(21510,3155),(21770,3194),(22050,3231),(22370,3275),(22720,3322),(23100,3371),(23130,3377),(23340,3403),(23570,3429),(23590,3434),(23780,3467),(23830,3472),(24120,3507),(24440,3550),(24760,3597),(25120,3644),(25170,3652),(25280,3670),(25420,3686),(25500,3696),(25580,3707),(25770,3731),(25920,3751),(25960,3759),(25970,3759),(26190,3788),(26470,3820),(26760,3859),(27090,3903),(27410,3951),(27760,3997),(28170,4049),(28340,4070)]
def c995tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c995 : PaidIndex 32 995 := by
  have sub : c995bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c995bounds.Sublist Caps113u10.bounds)
  exact c995tree.paid (domain := p113.wheel) (blocks := c995bounds) (fun c h => Caps113u10.sound c (sub h)) 32 995 (by decide +kernel)
def c996bounds : List (ℕ × ℕ) := [(18660,2713),(18752,2722),(18844,2735),(18908,2748),(18972,2758),(19056,2767),(19184,2778),(19296,2798),(19416,2814),(19524,2832),(19644,2848),(19800,2865),(19940,2888),(20104,2908),(20272,2932),(20448,2957),(20652,2982),(20888,3012),(21180,3046),(21480,3089),(21816,3133),(22180,3182),(22548,3235),(22972,3289),(23492,3351),(24052,3426),(24684,3508),(25344,3600),(26088,3697),(26948,3805),(27332,3858)]
def c996tree : CapTree := .leaf
theorem c996 : PaidIndex 32 996 := by
  have sub : c996bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c996bounds.Sublist Caps113u4.bounds)
  exact c996tree.paid (domain := p113.wheel) (blocks := c996bounds) (fun c h => Caps113u4.sound c (sub h)) 32 996 (by decide +kernel)
def c997bounds : List (ℕ × ℕ) := [(18044,2629),(18132,2639),(18216,2652),(18300,2664),(18428,2677),(18544,2695),(18652,2712),(18804,2728),(18924,2750),(19060,2768),(19228,2788),(19404,2811),(19568,2838),(19748,2862),(19940,2888),(20160,2915),(20376,2948),(20628,2980),(20932,3017),(21292,3062),(21676,3114),(22084,3170),(22524,3230),(23016,3294),(23596,3366),(24280,3451),(24996,3550),(25772,3656),(26364,3730)]
def c997tree : CapTree := .leaf
theorem c997 : PaidIndex 32 997 := by
  have sub : c997bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c997bounds.Sublist Caps113u4.bounds)
  exact c997tree.paid (domain := p113.wheel) (blocks := c997bounds) (fun c h => Caps113u4.sound c (sub h)) 32 997 (by decide +kernel)
def c998bounds : List (ℕ × ℕ) := [(17392,2542),(17436,2547),(17464,2553),(17516,2558),(17576,2565),(17640,2573),(17692,2583),(17736,2591),(17776,2597),(17836,2603),(17912,2612),(18000,2622),(18108,2636),(18216,2652),(18336,2668),(18484,2685),(18632,2707),(18808,2729),(18944,2754),(19160,2774),(19356,2806),(19540,2835),(19748,2862),(19956,2891),(20208,2923),(20484,2960),(20808,3000),(21180,3046),(21560,3102),(21992,3158),(22476,3221),(22988,3292),(23604,3367),(24304,3457),(25068,3560),(25428,3611)]
def c998tree : CapTree := .leaf
theorem c998 : PaidIndex 32 998 := by
  have sub : c998bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c998bounds.Sublist Caps113u4.bounds)
  exact c998tree.paid (domain := p113.wheel) (blocks := c998bounds) (fun c h => Caps113u4.sound c (sub h)) 32 998 (by decide +kernel)
def c999bounds : List (ℕ × ℕ) := [(16788,2462),(16820,2465),(16860,2470),(16888,2476),(16912,2480),(16940,2483),(16968,2487),(16984,2491),(17016,2494),(17044,2498),(17084,2503),(17136,2508),(17212,2516),(17288,2527),(17368,2538),(17448,2550),(17532,2562),(17640,2573),(17732,2590),(17840,2604),(17972,2619),(18132,2639),(18284,2662),(18484,2685),(18660,2713),(18860,2740),(19068,2769),(19324,2800),(19564,2837),(19856,2873),(20160,2915),(20484,2960),(20856,3008),(21292,3062),(21768,3126),(22292,3196),(22840,3273),(23512,3354),(24288,3452),(24528,3486)]
def c999tree : CapTree := .leaf
theorem c999 : PaidIndex 32 999 := by
  have sub : c999bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c999bounds.Sublist Caps113u4.bounds)
  exact c999tree.paid (domain := p113.wheel) (blocks := c999bounds) (fun c h => Caps113u4.sound c (sub h)) 32 999 (by decide +kernel)
def c1000bounds : List (ℕ × ℕ) := [(16676,2449),(17012,2493),(17404,2543),(17824,2602),(18316,2665),(18856,2737),(19448,2819),(19708,2856),(19920,2884),(20024,2894),(20316,2940),(20656,2983),(21064,3032),(21492,3093),(21984,3156),(22516,3228),(23132,3306),(23660,3375)]
def c1000tree : CapTree := (.slab .leaf .leaf)
theorem c1000 : PaidIndex 32 1000 := by
  have sub : c1000bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1000bounds.Sublist Caps113u4.bounds)
  exact c1000tree.paid (domain := p113.wheel) (blocks := c1000bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1000 (by decide +kernel)
def c1001bounds : List (ℕ × ℕ) := [(16500,2422),(16840,2468),(17236,2519),(17656,2578),(18140,2641),(18660,2713),(19260,2791),(19456,2822),(19464,2824),(19740,2859),(20068,2900),(20376,2948),(20764,2993),(21196,3050),(21676,3114),(22208,3184),(22760,3262),(23100,3304)]
def c1001tree : CapTree := (.slab .leaf .leaf)
theorem c1001 : PaidIndex 32 1001 := by
  have sub : c1001bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1001bounds.Sublist Caps113u4.bounds)
  exact c1001tree.paid (domain := p113.wheel) (blocks := c1001bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1001 (by decide +kernel)
def c1002bounds : List (ℕ × ℕ) := [(15896,2344),(16200,2382),(16544,2428),(16908,2479),(17332,2534),(17776,2597),(18300,2664),(18820,2731),(18868,2742),(19108,2770),(19228,2788),(19404,2811),(19708,2856),(20076,2901),(20424,2955),(20840,3006),(21328,3067),(21864,3139),(22456,3218),(22824,3270)]
def c1002tree : CapTree := (.slab .leaf .leaf)
theorem c1002 : PaidIndex 32 1002 := by
  have sub : c1002bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1002bounds.Sublist Caps113u4.bounds)
  exact c1002tree.paid (domain := p113.wheel) (blocks := c1002bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1002 (by decide +kernel)
def c1003bounds : List (ℕ × ℕ) := [(15344,2269),(15628,2305),(15924,2347),(16260,2392),(16632,2442),(17044,2498),(17524,2560),(18072,2632),(18156,2642),(18436,2678),(18556,2697),(18736,2720),(19008,2763),(19348,2804),(19696,2854),(20092,2906),(20508,2964),(21004,3026),(21536,3099),(22016,3163)]
def c1003tree : CapTree := (.slab .leaf .leaf)
theorem c1003 : PaidIndex 32 1003 := by
  have sub : c1003bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1003bounds.Sublist Caps113u4.bounds)
  exact c1003tree.paid (domain := p113.wheel) (blocks := c1003bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1003 (by decide +kernel)
def c1004bounds : List (ℕ × ℕ) := [(14848,2199),(15108,2238),(15420,2276),(15772,2324),(16172,2377),(16608,2438),(17084,2503),(17520,2559),(17644,2575),(17764,2594),(17912,2612),(18064,2630),(18384,2674),(18752,2722),(19168,2776),(19568,2838),(20040,2896),(20544,2967),(21120,3041),(21236,3055)]
def c1004tree : CapTree := (.slab .leaf .leaf)
theorem c1004 : PaidIndex 32 1004 := by
  have sub : c1004bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1004bounds.Sublist Caps113u4.bounds)
  exact c1004tree.paid (domain := p113.wheel) (blocks := c1004bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1004 (by decide +kernel)
def c1005bounds : List (ℕ × ℕ) := [(14340,2128),(14580,2165),(14852,2201),(15156,2243),(15516,2288),(15892,2343),(16328,2400),(16820,2465),(16876,2474),(17084,2503),(17288,2527),(17332,2534),(17600,2570),(17904,2610),(18240,2655),(18624,2705),(18996,2762),(19428,2817),(19900,2881),(20400,2951),(20484,2960)]
def c1005tree : CapTree := (.slab .leaf .leaf)
theorem c1005 : PaidIndex 32 1005 := by
  have sub : c1005bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1005bounds.Sublist Caps113u4.bounds)
  exact c1005tree.paid (domain := p113.wheel) (blocks := c1005bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1005 (by decide +kernel)
def c1006bounds : List (ℕ × ℕ) := [(13824,2058),(14052,2090),(14324,2125),(14584,2166),(14872,2205),(15204,2248),(15580,2299),(16000,2356),(16260,2392),(16440,2414),(16472,2419),(16632,2442),(16688,2451),(16860,2470),(17092,2504),(17368,2538),(17668,2579),(18004,2624),(18384,2674),(18816,2730),(19276,2795),(19760,2863)]
def c1006tree : CapTree := (.slab .leaf .leaf)
theorem c1006 : PaidIndex 32 1006 := by
  have sub : c1006bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1006bounds.Sublist Caps113u4.bounds)
  exact c1006tree.paid (domain := p113.wheel) (blocks := c1006bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1006 (by decide +kernel)
def c1007bounds : List (ℕ × ℕ) := [(13352,1993),(13584,2023),(13836,2059),(14104,2097),(14408,2138),(14732,2184),(15060,2232),(15460,2283),(15708,2314),(15876,2339),(15896,2344),(16052,2364),(16108,2372),(16244,2390),(16456,2418),(16684,2450),(16944,2484),(17260,2523),(17600,2570),(17984,2620),(18436,2678),(18892,2745),(19060,2768)]
def c1007tree : CapTree := (.slab .leaf .leaf)
theorem c1007 : PaidIndex 32 1007 := by
  have sub : c1007bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1007bounds.Sublist Caps113u4.bounds)
  exact c1007tree.paid (domain := p113.wheel) (blocks := c1007bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1007 (by decide +kernel)
def c1008bounds : List (ℕ × ℕ) := [(13172,1969),(13368,1997),(13604,2027),(13864,2063),(14152,2102),(14460,2146),(14796,2193),(15168,2244),(15516,2288),(15548,2293),(15688,2311),(15848,2336),(16036,2360),(16228,2388),(16448,2417),(16684,2450),(16952,2485),(17276,2525),(17640,2573),(18028,2626),(18384,2674)]
def c1008tree : CapTree := (.slab .leaf .leaf)
theorem c1008 : PaidIndex 32 1008 := by
  have sub : c1008bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1008bounds.Sublist Caps113u4.bounds)
  exact c1008tree.paid (domain := p113.wheel) (blocks := c1008bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1008 (by decide +kernel)
def c1009bounds : List (ℕ × ℕ) := [(12888,1928),(13088,1957),(13320,1987),(13580,2022),(13860,2061),(14180,2105),(14496,2153),(14852,2201),(15108,2238),(15236,2253),(15252,2255),(15364,2271),(15384,2272),(15556,2294),(15740,2320),(15924,2347),(16148,2375),(16396,2408),(16652,2445),(16940,2483),(17280,2526),(17652,2577),(18096,2633),(18164,2645)]
def c1009tree : CapTree := (.slab .leaf .leaf)
theorem c1009 : PaidIndex 32 1009 := by
  have sub : c1009bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1009bounds.Sublist Caps113u4.bounds)
  exact c1009tree.paid (domain := p113.wheel) (blocks := c1009bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1009 (by decide +kernel)
def c1010bounds : List (ℕ × ℕ) := [(12400,1864),(12544,1884),(12708,1906),(12908,1931),(13128,1962),(13360,1995),(13624,2030),(13920,2070),(14240,2115),(14564,2162),(14572,2164),(14672,2174),(14784,2190),(14884,2207),(14928,2214),(14992,2221),(15008,2225),(15108,2238),(15252,2255),(15420,2276),(15592,2302),(15788,2327),(16000,2356),(16228,2388),(16500,2422),(16808,2463),(17140,2509),(17516,2558),(17732,2590)]
def c1010tree : CapTree := (.slab .leaf .leaf)
theorem c1010 : PaidIndex 32 1010 := by
  have sub : c1010bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1010bounds.Sublist Caps113u4.bounds)
  exact c1010tree.paid (domain := p113.wheel) (blocks := c1010bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1010 (by decide +kernel)
def c1011bounds : List (ℕ × ℕ) := [(12040,1809),(12252,1839),(12464,1871),(12684,1902),(12948,1937),(13216,1977),(13540,2018),(13900,2068),(14104,2097),(14240,2115),(14312,2123),(14396,2136),(14484,2151),(14540,2159),(14704,2181),(14872,2205),(15052,2231),(15272,2258),(15532,2291),(15800,2330),(16104,2370),(16440,2414),(16828,2466),(17104,2506)]
def c1011tree : CapTree := (.slab .leaf .leaf)
theorem c1011 : PaidIndex 32 1011 := by
  have sub : c1011bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1011bounds.Sublist Caps113u4.bounds)
  exact c1011tree.paid (domain := p113.wheel) (blocks := c1011bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1011 (by decide +kernel)
def c1012bounds : List (ℕ × ℕ) := [(11580,1750),(11732,1773),(11928,1796),(12124,1826),(12348,1855),(12604,1890),(12904,1930),(13200,1975),(13560,2021),(13620,2029),(13744,2048),(13896,2067),(13960,2076),(13980,2079),(14044,2089),(14224,2112),(14420,2139),(14596,2168),(14804,2195),(15012,2226),(15264,2256),(15560,2295),(15880,2340),(16228,2388),(16500,2422)]
def c1012tree : CapTree := (.slab .leaf .leaf)
theorem c1012 : PaidIndex 32 1012 := by
  have sub : c1012bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1012bounds.Sublist Caps113u4.bounds)
  exact c1012tree.paid (domain := p113.wheel) (blocks := c1012bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1012 (by decide +kernel)
def c1013bounds : List (ℕ × ℕ) := [(11172,1694),(11304,1713),(11452,1733),(11616,1756),(11772,1781),(11996,1805),(12252,1839),(12504,1878),(12808,1917),(13116,1961),(13144,1964),(13200,1975),(13324,1988),(13440,2005),(13496,2014),(13584,2023),(13716,2045),(13876,2065),(14044,2089),(14240,2115),(14440,2143),(14672,2174),(14896,2209),(15156,2243),(15456,2281),(15788,2327),(15916,2346)]
def c1013tree : CapTree := (.slab .leaf .leaf)
theorem c1013 : PaidIndex 32 1013 := by
  have sub : c1013bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1013bounds.Sublist Caps113u4.bounds)
  exact c1013tree.paid (domain := p113.wheel) (blocks := c1013bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1013 (by decide +kernel)
def c1014bounds : List (ℕ × ℕ) := [(10820,1642),(10972,1665),(11120,1688),(11296,1711),(11484,1738),(11704,1767),(11944,1801),(12248,1838),(12560,1885),(12672,1900),(12780,1915),(12908,1931),(12924,1933),(13024,1948),(13036,1951),(13172,1969),(13344,1991),(13536,2017),(13736,2046),(13960,2076),(14212,2110),(14468,2148),(14740,2186),(15028,2228),(15352,2270)]
def c1014tree : CapTree := (.slab .leaf .leaf)
theorem c1014 : PaidIndex 32 1014 := by
  have sub : c1014bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1014bounds.Sublist Caps113u4.bounds)
  exact c1014tree.paid (domain := p113.wheel) (blocks := c1014bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1014 (by decide +kernel)
def c1015bounds : List (ℕ × ℕ) := [(10444,1590),(10616,1612),(10776,1638),(10964,1663),(11140,1692),(11360,1719),(11600,1753),(11888,1790),(12212,1834),(12252,1839),(12356,1857),(12480,1873),(12544,1884),(12572,1888),(12608,1891),(12752,1911),(12924,1933),(13096,1959),(13308,1985),(13536,2017),(13780,2052),(14044,2089),(14340,2128),(14656,2173),(14808,2196)]
def c1015tree : CapTree := (.slab .leaf .leaf)
theorem c1015 : PaidIndex 32 1015 := by
  have sub : c1015bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1015bounds.Sublist Caps113u4.bounds)
  exact c1015tree.paid (domain := p113.wheel) (blocks := c1015bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1015 (by decide +kernel)
def c1016bounds : List (ℕ × ℕ) := [(10080,1540),(10220,1559),(10380,1581),(10576,1606),(10768,1636),(10980,1666),(11200,1698),(11452,1733),(11724,1771),(11764,1779),(11844,1787),(11940,1799),(12064,1814),(12136,1827),(12208,1833),(12348,1855),(12492,1876),(12660,1897),(12844,1923),(13036,1951),(13248,1981),(13492,2013),(13752,2050),(14044,2089),(14284,2119)]
def c1016tree : CapTree := (.slab .leaf .leaf)
theorem c1016 : PaidIndex 32 1016 := by
  have sub : c1016bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1016bounds.Sublist Caps113u4.bounds)
  exact c1016tree.paid (domain := p113.wheel) (blocks := c1016bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1016 (by decide +kernel)
def c1017bounds : List (ℕ × ℕ) := [(9744,1490),(9900,1511),(10052,1535),(10220,1559),(10420,1585),(10644,1616),(10860,1651),(11100,1684),(11376,1722),(11452,1733),(11536,1744),(11620,1757),(11688,1764),(11712,1769),(11720,1770),(11820,1784),(11944,1801),(12088,1819),(12264,1841),(12448,1868),(12628,1896),(12852,1924),(13092,1958),(13356,1994),(13664,2035),(13780,2052)]
def c1017tree : CapTree := (.slab .leaf .leaf)
theorem c1017 : PaidIndex 32 1017 := by
  have sub : c1017bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1017bounds.Sublist Caps113u4.bounds)
  exact c1017tree.paid (domain := p113.wheel) (blocks := c1017bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1017 (by decide +kernel)
def c1018bounds : List (ℕ × ℕ) := [(9412,1447),(9560,1467),(9744,1490),(9948,1518),(10144,1550),(10380,1581),(10644,1616),(10928,1659),(11008,1670),(11104,1685),(11204,1699),(11240,1703),(11304,1713),(11328,1715),(11456,1734),(11600,1753),(11740,1775),(11928,1796),(12120,1824),(12348,1855),(12604,1890),(12900,1929),(13192,1974),(13292,1983)]
def c1018tree : CapTree := (.slab .leaf .leaf)
theorem c1018 : PaidIndex 32 1018 := by
  have sub : c1018bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1018bounds.Sublist Caps113u4.bounds)
  exact c1018tree.paid (domain := p113.wheel) (blocks := c1018bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1018 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨995, c995⟩,⟨996, c996⟩,⟨997, c997⟩,⟨998, c998⟩,⟨999, c999⟩,⟨1000, c1000⟩,⟨1001, c1001⟩,⟨1002, c1002⟩,⟨1003, c1003⟩,⟨1004, c1004⟩,⟨1005, c1005⟩,⟨1006, c1006⟩,⟨1007, c1007⟩,⟨1008, c1008⟩,⟨1009, c1009⟩,⟨1010, c1010⟩,⟨1011, c1011⟩,⟨1012, c1012⟩,⟨1013, c1013⟩,⟨1014, c1014⟩,⟨1015, c1015⟩,⟨1016, c1016⟩,⟨1017, c1017⟩,⟨1018, c1018⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1019bounds : List (ℕ × ℕ) := [(9064,1399),(9160,1413),(9280,1429),(9420,1448),(9580,1469),(9768,1494),(9968,1524),(10176,1554),(10428,1587),(10624,1613),(10716,1627),(10820,1642),(10912,1658),(11040,1672),(11136,1690),(11260,1706),(11400,1725),(11564,1747),(11728,1772),(11928,1796),(12184,1828),(12436,1867),(12700,1905),(12820,1921)]
def c1019tree : CapTree := (.slab .leaf .leaf)
theorem c1019 : PaidIndex 32 1019 := by
  have sub : c1019bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1019bounds.Sublist Caps113u4.bounds)
  exact c1019tree.paid (domain := p113.wheel) (blocks := c1019bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1019 (by decide +kernel)
def c1020bounds : List (ℕ × ℕ) := [(8760,1353),(8860,1368),(8964,1384),(9072,1400),(9204,1417),(9332,1437),(9484,1457),(9688,1481),(9904,1513),(10112,1547),(10220,1559),(10296,1568),(10372,1579),(10448,1591),(10532,1601),(10548,1602),(10664,1618),(10768,1636),(10884,1652),(11000,1669),(11116,1687),(11256,1705),(11412,1726),(11580,1750),(11744,1776),(11944,1801),(12200,1832),(12368,1860)]
def c1020tree : CapTree := (.slab .leaf .leaf)
theorem c1020 : PaidIndex 32 1020 := by
  have sub : c1020bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1020bounds.Sublist Caps113u4.bounds)
  exact c1020tree.paid (domain := p113.wheel) (blocks := c1020bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1020 (by decide +kernel)
def c1021bounds : List (ℕ × ℕ) := [(8476,1312),(8608,1329),(8744,1350),(8872,1371),(8992,1391),(9140,1410),(9320,1434),(9524,1462),(9768,1494),(9900,1511),(9972,1525),(10012,1532),(10056,1536),(10132,1549),(10168,1553),(10232,1561),(10356,1576),(10476,1595),(10628,1614),(10772,1637),(10928,1659),(11088,1682),(11268,1708),(11464,1736),(11700,1766),(11928,1796)]
def c1021tree : CapTree := (.slab .leaf .leaf)
theorem c1021 : PaidIndex 32 1021 := by
  have sub : c1021bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1021bounds.Sublist Caps113u4.bounds)
  exact c1021tree.paid (domain := p113.wheel) (blocks := c1021bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1021 (by decide +kernel)
def c1022bounds : List (ℕ × ℕ) := [(8268,1286),(8384,1300),(8520,1319),(8684,1340),(8852,1366),(9000,1392),(9196,1416),(9408,1446),(9684,1480),(9780,1496),(9812,1501),(9900,1511),(9988,1529),(10092,1543),(10220,1559),(10372,1579),(10548,1602),(10720,1629),(10900,1656),(11100,1684),(11328,1715),(11508,1740)]
def c1022tree : CapTree := (.slab .leaf .leaf)
theorem c1022 : PaidIndex 32 1022 := by
  have sub : c1022bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1022bounds.Sublist Caps113u4.bounds)
  exact c1022tree.paid (domain := p113.wheel) (blocks := c1022bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1022 (by decide +kernel)
def c1023bounds : List (ℕ × ℕ) := [(8176,1271),(8268,1286),(8384,1300),(8520,1319),(8684,1340),(8852,1366),(9000,1392),(9196,1416),(9408,1446),(9528,1463),(9584,1470),(9600,1472),(9700,1483),(9792,1498),(9904,1513),(10000,1530),(10104,1545),(10232,1561),(10380,1581),(10568,1604),(10748,1633),(10932,1660),(11132,1689),(11232,1702)]
def c1023tree : CapTree := (.slab .leaf .leaf)
theorem c1023 : PaidIndex 32 1023 := by
  have sub : c1023bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1023bounds.Sublist Caps113u4.bounds)
  exact c1023tree.paid (domain := p113.wheel) (blocks := c1023bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1023 (by decide +kernel)
def c1024bounds : List (ℕ × ℕ) := [(7920,1232),(8028,1250),(8140,1267),(8260,1285),(8400,1302),(8572,1326),(8760,1353),(8952,1382),(9160,1413),(9204,1417),(9264,1427),(9328,1436),(9408,1446),(9472,1456),(9492,1458),(9592,1471),(9728,1487),(9880,1508),(10008,1531),(10152,1551),(10348,1574),(10568,1604),(10776,1638),(11008,1670),(11100,1684)]
def c1024tree : CapTree := (.slab .leaf .leaf)
theorem c1024 : PaidIndex 32 1024 := by
  have sub : c1024bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1024bounds.Sublist Caps113u4.bounds)
  exact c1024tree.paid (domain := p113.wheel) (blocks := c1024bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1024 (by decide +kernel)
def c1025bounds : List (ℕ × ℕ) := [(7620,1189),(7704,1202),(7800,1215),(7908,1231),(8020,1247),(8132,1266),(8256,1284),(8400,1302),(8572,1326),(8760,1353),(8860,1368),(8904,1374),(8948,1381),(8960,1383),(8976,1387),(9000,1392),(9032,1395),(9072,1400),(9124,1407),(9140,1410),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9816,1502),(9960,1521),(10100,1544),(10276,1566),(10460,1593),(10680,1621),(10708,1626)]
def c1025tree : CapTree := (.slab .leaf .leaf)
theorem c1025 : PaidIndex 32 1025 := by
  have sub : c1025bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1025bounds.Sublist Caps113u4.bounds)
  exact c1025tree.paid (domain := p113.wheel) (blocks := c1025bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1025 (by decide +kernel)
def c1026bounds : List (ℕ × ℕ) := [(7324,1153),(7364,1160),(7428,1166),(7512,1176),(7620,1189),(7728,1207),(7860,1224),(7996,1245),(8132,1266),(8288,1288),(8480,1313),(8560,1325),(8620,1332),(8688,1341),(8700,1343),(8752,1352),(8824,1362),(8900,1373),(8964,1384),(9032,1395),(9100,1405),(9196,1416),(9288,1430),(9404,1445),(9528,1463),(9692,1482),(9880,1508),(10056,1536),(10252,1564),(10328,1572)]
def c1026tree : CapTree := (.slab .leaf .leaf)
theorem c1026 : PaidIndex 32 1026 := by
  have sub : c1026bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1026bounds.Sublist Caps113u4.bounds)
  exact c1026tree.paid (domain := p113.wheel) (blocks := c1026bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1026 (by decide +kernel)
def c1027bounds : List (ℕ × ℕ) := [(7096,1118),(7168,1129),(7240,1140),(7320,1151),(7412,1164),(7528,1179),(7668,1197),(7836,1220),(8012,1246),(8192,1274),(8256,1284),(8304,1290),(8344,1297),(8400,1302),(8404,1304),(8480,1313),(8516,1319),(8560,1325),(8664,1337),(8760,1353),(8864,1369),(8964,1384),(9072,1400),(9204,1417),(9336,1438),(9504,1459),(9708,1485),(9944,1517),(9960,1521)]
def c1027tree : CapTree := (.slab .leaf .leaf)
theorem c1027 : PaidIndex 32 1027 := by
  have sub : c1027bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1027bounds.Sublist Caps113u4.bounds)
  exact c1027tree.paid (domain := p113.wheel) (blocks := c1027bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1027 (by decide +kernel)
def c1028bounds : List (ℕ × ℕ) := [(6872,1083),(6948,1096),(7028,1108),(7112,1121),(7200,1133),(7300,1148),(7412,1164),(7576,1182),(7728,1207),(7920,1232),(7988,1243),(8040,1251),(8080,1259),(8116,1263),(8132,1266),(8192,1274),(8220,1278),(8248,1283),(8324,1292),(8404,1304),(8496,1316),(8616,1331),(8744,1350),(8868,1370),(8984,1389),(9124,1407),(9280,1429),(9456,1454),(9608,1474)]
def c1028tree : CapTree := (.slab .leaf .leaf)
theorem c1028 : PaidIndex 32 1028 := by
  have sub : c1028bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1028bounds.Sublist Caps113u4.bounds)
  exact c1028tree.paid (domain := p113.wheel) (blocks := c1028bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1028 (by decide +kernel)
def c1029bounds : List (ℕ × ℕ) := [(6624,1048),(6692,1059),(6780,1070),(6876,1084),(6976,1099),(7080,1115),(7192,1132),(7312,1150),(7468,1169),(7652,1194),(7704,1202),(7760,1209),(7828,1218),(7856,1223),(7896,1229),(7936,1235),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(9000,1392),(9160,1413),(9268,1428)]
def c1029tree : CapTree := (.slab .leaf .leaf)
theorem c1029 : PaidIndex 32 1029 := by
  have sub : c1029bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1029bounds.Sublist Caps113u4.bounds)
  exact c1029tree.paid (domain := p113.wheel) (blocks := c1029bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1029 (by decide +kernel)
def c1030bounds : List (ℕ × ℕ) := [(6552,1036),(6612,1047),(6680,1057),(6760,1068),(6852,1080),(6944,1095),(7044,1110),(7148,1126),(7264,1143),(7392,1161),(7576,1182),(7608,1188),(7652,1194),(7660,1196),(7700,1201),(7760,1209),(7828,1218),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8592,1327),(8732,1349),(8872,1371),(8940,1380)]
def c1030tree : CapTree := (.slab .leaf .leaf)
theorem c1030 : PaidIndex 32 1030 := by
  have sub : c1030bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1030bounds.Sublist Caps113u4.bounds)
  exact c1030tree.paid (domain := p113.wheel) (blocks := c1030bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1030 (by decide +kernel)
def c1031bounds : List (ℕ × ℕ) := [(6412,1016),(6500,1029),(6580,1043),(6676,1056),(6780,1070),(6892,1088),(7012,1106),(7144,1125),(7284,1146),(7416,1165),(7468,1169),(7516,1177),(7568,1181),(7592,1184),(7660,1196),(7728,1207),(7828,1218),(7924,1234),(8024,1249),(8124,1265),(8232,1280),(8344,1297),(8492,1315),(8668,1338),(8832,1364)]
def c1031tree : CapTree := (.slab .leaf .leaf)
theorem c1031 : PaidIndex 32 1031 := by
  have sub : c1031bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1031bounds.Sublist Caps113u4.bounds)
  exact c1031tree.paid (domain := p113.wheel) (blocks := c1031bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1031 (by decide +kernel)
def c1032bounds : List (ℕ × ℕ) := [(6172,982),(6232,991),(6292,1000),(6368,1010),(6448,1022),(6540,1034),(6636,1050),(6744,1065),(6872,1083),(6996,1103),(7124,1123),(7204,1135),(7264,1143),(7284,1146),(7360,1159),(7392,1161),(7488,1171),(7628,1191),(7788,1214),(7800,1215),(7896,1229),(7960,1239),(7984,1242),(7996,1245),(8100,1261),(8208,1277),(8332,1294),(8488,1314),(8624,1333)]
def c1032tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1032 : PaidIndex 32 1032 := by
  have sub : c1032bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1032bounds.Sublist Caps113u4.bounds)
  exact c1032tree.paid (domain := p113.wheel) (blocks := c1032bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1032 (by decide +kernel)
def c1033bounds : List (ℕ × ℕ) := [(5996,954),(6060,967),(6144,979),(6248,992),(6360,1009),(6480,1026),(6604,1046),(6748,1066),(6908,1090),(6928,1092),(6976,1099),(7012,1106),(7060,1112),(7084,1116),(7108,1120),(7136,1125),(7152,1127),(7200,1133),(7260,1142),(7320,1151),(7392,1161),(7492,1172),(7608,1188),(7728,1207),(7872,1226),(8024,1249),(8188,1273),(8320,1291)]
def c1033tree : CapTree := (.slab .leaf .leaf)
theorem c1033 : PaidIndex 32 1033 := by
  have sub : c1033bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1033bounds.Sublist Caps113u4.bounds)
  exact c1033tree.paid (domain := p113.wheel) (blocks := c1033bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1033 (by decide +kernel)
def c1034bounds : List (ℕ × ℕ) := [(5772,923),(5836,933),(5916,943),(6004,956),(6096,970),(6192,985),(6300,1001),(6420,1018),(6556,1037),(6668,1055),(6692,1059),(6696,1060),(6724,1061),(6760,1068),(6792,1073),(6832,1078),(6864,1082),(6876,1084),(6888,1087),(6928,1092),(6980,1100),(7028,1108),(7084,1116),(7144,1125),(7200,1133),(7264,1143),(7324,1153),(7404,1163),(7512,1176),(7648,1193),(7788,1214),(7948,1237),(8024,1249)]
def c1034tree : CapTree := (.slab .leaf .leaf)
theorem c1034 : PaidIndex 32 1034 := by
  have sub : c1034bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1034bounds.Sublist Caps113u4.bounds)
  exact c1034tree.paid (domain := p113.wheel) (blocks := c1034bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1034 (by decide +kernel)
def c1035bounds : List (ℕ × ℕ) := [(5556,893),(5616,901),(5708,911),(5804,926),(5908,942),(6020,959),(6136,977),(6272,996),(6420,1018),(6448,1022),(6484,1028),(6520,1033),(6560,1039),(6576,1042),(6588,1045),(6636,1050),(6648,1053),(6688,1058),(6748,1066),(6808,1075),(6876,1084),(6948,1096),(7024,1107),(7104,1119),(7192,1132),(7284,1146),(7392,1161),(7516,1177),(7672,1198),(7740,1209)]
def c1035tree : CapTree := (.slab .leaf .leaf)
theorem c1035 : PaidIndex 32 1035 := by
  have sub : c1035bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1035bounds.Sublist Caps113u4.bounds)
  exact c1035tree.paid (domain := p113.wheel) (blocks := c1035bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1035 (by decide +kernel)
def c1036bounds : List (ℕ × ℕ) := [(5368,867),(5416,875),(5480,882),(5556,893),(5652,905),(5760,921),(5880,938),(6012,958),(6144,979),(6232,991),(6276,997),(6300,1001),(6316,1004),(6380,1011),(6416,1017),(6440,1021),(6516,1031),(6580,1043),(6648,1053),(6740,1064),(6844,1079),(6944,1095),(7056,1111),(7168,1129),(7288,1147),(7428,1166),(7468,1169)]
def c1036tree : CapTree := (.slab .leaf .leaf)
theorem c1036 : PaidIndex 32 1036 := by
  have sub : c1036bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1036bounds.Sublist Caps113u4.bounds)
  exact c1036tree.paid (domain := p113.wheel) (blocks := c1036bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1036 (by decide +kernel)
def c1037bounds : List (ℕ × ℕ) := [(5192,841),(5256,848),(5332,860),(5392,872),(5480,882),(5596,897),(5736,916),(5880,938),(6024,960),(6036,962),(6060,967),(6112,974),(6172,982),(6192,985),(6248,992),(6316,1004),(6408,1015),(6512,1030),(6604,1046),(6724,1061),(6856,1081),(6988,1102),(7124,1123),(7200,1133)]
def c1037tree : CapTree := (.slab .leaf .leaf)
theorem c1037 : PaidIndex 32 1037 := by
  have sub : c1037bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1037bounds.Sublist Caps113u4.bounds)
  exact c1037tree.paid (domain := p113.wheel) (blocks := c1037bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1037 (by decide +kernel)
def c1038bounds : List (ℕ × ℕ) := [(5016,815),(5068,823),(5136,831),(5196,842),(5268,851),(5356,864),(5444,879),(5556,893),(5708,911),(5820,929),(5860,936),(5880,938),(5952,947),(5980,952),(6020,959),(6096,970),(6172,982),(6264,994),(6360,1009),(6472,1025),(6580,1043),(6696,1060),(6844,1079),(6948,1096)]
def c1038tree : CapTree := (.slab .leaf .leaf)
theorem c1038 : PaidIndex 32 1038 := by
  have sub : c1038bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1038bounds.Sublist Caps113u4.bounds)
  exact c1038tree.paid (domain := p113.wheel) (blocks := c1038bounds) (fun c h => Caps113u4.sound c (sub h)) 32 1038 (by decide +kernel)
def c1039bounds : List (ℕ × ℕ) := [(4892,787),(4984,803),(5102,818),(5238,838),(5370,860),(5558,882),(5678,898),(5756,912),(5766,915),(5769,917),(5882,930),(6006,948),(6152,968),(6316,992),(6482,1018),(6656,1045),(6700,1050)]
def c1039tree : CapTree := (.slab .leaf .leaf)
theorem c1039 : PaidIndex 32 1039 := by
  have sub : c1039bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1039bounds.Sublist Caps113u1.bounds)
  exact c1039tree.paid (domain := p113.wheel) (blocks := c1039bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1039 (by decide +kernel)
def c1040bounds : List (ℕ × ℕ) := [(4720,763),(4806,777),(4924,792),(5042,811),(5186,831),(5348,855),(5462,870),(5556,881),(5568,883),(5574,884),(5698,902),(5810,922),(5958,940),(6114,964),(6308,990),(6462,1013)]
def c1040tree : CapTree := (.slab .leaf .leaf)
theorem c1040 : PaidIndex 32 1040 := by
  have sub : c1040bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1040bounds.Sublist Caps113u1.bounds)
  exact c1040tree.paid (domain := p113.wheel) (blocks := c1040bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1040 (by decide +kernel)
def c1041bounds : List (ℕ × ℕ) := [(4552,737),(4643,750),(4734,765),(4838,780),(4956,797),(5090,817),(5250,839),(5258,840),(5312,851),(5370,860),(5374,861),(5450,869),(5558,882),(5686,900),(5806,920),(5958,940),(6114,964),(6234,979)]
def c1041tree : CapTree := (.slab .leaf .leaf)
theorem c1041 : PaidIndex 32 1041 := by
  have sub : c1041bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1041bounds.Sublist Caps113u1.bounds)
  exact c1041tree.paid (domain := p113.wheel) (blocks := c1041bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1041 (by decide +kernel)
def c1042bounds : List (ℕ × ℕ) := [(4412,715),(4500,730),(4622,744),(4728,764),(4846,782),(4980,802),(5066,813),(5130,823),(5136,824),(5187,832),(5192,833),(5268,843),(5352,856),(5450,869),(5592,885),(5732,908),(5886,931),(6013,950)]
def c1042tree : CapTree := (.slab .leaf .leaf)
theorem c1042 : PaidIndex 32 1042 := by
  have sub : c1042bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1042bounds.Sublist Caps113u1.bounds)
  exact c1042tree.paid (domain := p113.wheel) (blocks := c1042bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1042 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1019, c1019⟩,⟨1020, c1020⟩,⟨1021, c1021⟩,⟨1022, c1022⟩,⟨1023, c1023⟩,⟨1024, c1024⟩,⟨1025, c1025⟩,⟨1026, c1026⟩,⟨1027, c1027⟩,⟨1028, c1028⟩,⟨1029, c1029⟩,⟨1030, c1030⟩,⟨1031, c1031⟩,⟨1032, c1032⟩,⟨1033, c1033⟩,⟨1034, c1034⟩,⟨1035, c1035⟩,⟨1036, c1036⟩,⟨1037, c1037⟩,⟨1038, c1038⟩,⟨1039, c1039⟩,⟨1040, c1040⟩,⟨1041, c1041⟩,⟨1042, c1042⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1043bounds : List (ℕ × ℕ) := [(4254,692),(4356,706),(4442,723),(4552,737),(4670,755),(4800,775),(4892,787),(4950,796),(4956,797),(5007,806),(5026,808),(5112,819),(5192,833),(5286,846),(5376,861),(5502,876),(5670,897),(5800,919)]
def c1043tree : CapTree := (.slab .leaf .leaf)
theorem c1043 : PaidIndex 32 1043 := by
  have sub : c1043bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1043bounds.Sublist Caps113u1.bounds)
  exact c1043tree.paid (domain := p113.wheel) (blocks := c1043bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1043 (by decide +kernel)
def c1044bounds : List (ℕ × ℕ) := [(4160,677),(4246,690),(4346,705),(4436,720),(4552,737),(4686,756),(4772,770),(4806,777),(4833,780),(4866,784),(4944,794),(5012,807),(5102,818),(5190,832),(5292,847),(5402,863),(5556,881),(5595,886)]
def c1044tree : CapTree := (.slab .leaf .leaf)
theorem c1044 : PaidIndex 32 1044 := by
  have sub : c1044bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1044bounds.Sublist Caps113u1.bounds)
  exact c1044tree.paid (domain := p113.wheel) (blocks := c1044bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1044 (by decide +kernel)
def c1045bounds : List (ℕ × ℕ) := [(4112,672),(4208,685),(4330,701),(4436,720),(4570,739),(4714,760),(4720,763),(4780,772),(4846,782),(4928,793),(5010,806),(5118,820),(5234,837),(5352,856),(5462,870)]
def c1045tree : CapTree := (.slab .leaf .leaf)
theorem c1045 : PaidIndex 32 1045 := by
  have sub : c1045bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1045bounds.Sublist Caps113u1.bounds)
  exact c1045tree.paid (domain := p113.wheel) (blocks := c1045bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1045 (by decide +kernel)
def c1046bounds : List (ℕ × ℕ) := [(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4500,730),(4580,740),(4652,753),(4734,765),(4822,779),(4928,793),(5042,811),(5180,829),(5324,852),(5397,863)]
def c1046tree : CapTree := .leaf
theorem c1046 : PaidIndex 32 1046 := by
  have sub : c1046bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1046bounds.Sublist Caps113u1.bounds)
  exact c1046tree.paid (domain := p113.wheel) (blocks := c1046bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1046 (by decide +kernel)
def c1047bounds : List (ℕ × ℕ) := [(3782,619),(3796,623),(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5206,835)]
def c1047tree : CapTree := .leaf
theorem c1047 : PaidIndex 32 1047 := by
  have sub : c1047bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1047bounds.Sublist Caps113u1.bounds)
  exact c1047tree.paid (domain := p113.wheel) (blocks := c1047bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1047 (by decide +kernel)
def c1048bounds : List (ℕ × ℕ) := [(3704,609),(3788,621),(3894,635),(3995,652),(4104,670),(4238,688),(4246,690),(4314,699),(4346,705),(4382,711),(4436,720),(4504,731),(4606,742),(4712,759),(4802,776),(4908,791),(5021,808)]
def c1048tree : CapTree := (.slab .leaf .leaf)
theorem c1048 : PaidIndex 32 1048 := by
  have sub : c1048bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1048bounds.Sublist Caps113u1.bounds)
  exact c1048tree.paid (domain := p113.wheel) (blocks := c1048bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1048 (by decide +kernel)
def c1049bounds : List (ℕ × ℕ) := [(3572,590),(3656,601),(3750,615),(3862,630),(3972,649),(4082,668),(4086,669),(4142,675),(4195,682),(4206,684),(4298,695),(4380,710),(4442,723),(4536,734),(4640,749),(4740,766),(4843,782)]
def c1049tree : CapTree := (.slab .leaf .leaf)
theorem c1049 : PaidIndex 32 1049 := by
  have sub : c1049bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1049bounds.Sublist Caps113u1.bounds)
  exact c1049tree.paid (domain := p113.wheel) (blocks := c1049bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1049 (by decide +kernel)
def c1050bounds : List (ℕ × ℕ) := [(3456,573),(3532,584),(3630,597),(3744,614),(3882,633),(3972,649),(4016,656),(4032,659),(4049,663),(4086,669),(4164,678),(4246,690),(4346,705),(4436,720),(4552,737),(4672,756)]
def c1050tree : CapTree := (.slab .leaf .leaf)
theorem c1050 : PaidIndex 32 1050 := by
  have sub : c1050bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1050bounds.Sublist Caps113u1.bounds)
  exact c1050tree.paid (domain := p113.wheel) (blocks := c1050bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1050 (by decide +kernel)
def c1051bounds : List (ℕ × ℕ) := [(3336,554),(3400,565),(3462,575),(3546,586),(3648,600),(3766,617),(3834,627),(3908,637),(3972,649),(4036,660),(4106,671),(4202,683),(4314,699),(4427,717),(4507,732)]
def c1051tree : CapTree := (.slab .leaf .leaf)
theorem c1051 : PaidIndex 32 1051 := by
  have sub : c1051bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1051bounds.Sublist Caps113u1.bounds)
  exact c1051tree.paid (domain := p113.wheel) (blocks := c1051bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1051 (by decide +kernel)
def c1052bounds : List (ℕ × ℕ) := [(3290,548),(3348,558),(3416,567),(3512,579),(3618,595),(3736,613),(3772,618),(3788,621),(3872,631),(3960,645),(4032,659),(4106,671),(4206,684),(4326,700),(4347,706)]
def c1052tree : CapTree := (.slab .leaf .leaf)
theorem c1052 : PaidIndex 32 1052 := by
  have sub : c1052bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1052bounds.Sublist Caps113u1.bounds)
  exact c1052tree.paid (domain := p113.wheel) (blocks := c1052bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1052 (by decide +kernel)
def c1053bounds : List (ℕ × ℕ) := [(3216,537),(3288,547),(3354,559),(3438,570),(3532,584),(3648,600),(3700,608),(3728,613),(3780,618),(3872,631),(3962,646),(4040,661),(4142,675),(4254,692),(4295,695)]
def c1053tree : CapTree := (.slab .leaf .leaf)
theorem c1053 : PaidIndex 32 1053 := by
  have sub : c1053bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1053bounds.Sublist Caps113u1.bounds)
  exact c1053tree.paid (domain := p113.wheel) (blocks := c1053bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1053 (by decide +kernel)
def c1054bounds : List (ℕ × ℕ) := [(3131,520),(3186,533),(3260,542),(3342,555),(3428,569),(3526,583),(3552,587),(3612,594),(3641,600),(3668,604),(3736,613),(3812,625),(3908,637),(3995,652),(4082,668),(4193,682)]
def c1054tree : CapTree := (.slab .leaf .leaf)
theorem c1054 : PaidIndex 32 1054 := by
  have sub : c1054bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1054bounds.Sublist Caps113u1.bounds)
  exact c1054tree.paid (domain := p113.wheel) (blocks := c1054bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1054 (by decide +kernel)
def c1055bounds : List (ℕ × ℕ) := [(3002,502),(3072,511),(3140,523),(3210,535),(3288,547),(3360,560),(3416,567),(3444,571),(3446,572),(3500,576),(3514,580),(3546,586),(3586,593),(3648,600),(3710,610),(3788,621),(3890,634),(3976,651),(4045,663)]
def c1055tree : CapTree := (.slab .leaf .leaf)
theorem c1055 : PaidIndex 32 1055 := by
  have sub : c1055bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1055bounds.Sublist Caps113u1.bounds)
  exact c1055tree.paid (domain := p113.wheel) (blocks := c1055bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1055 (by decide +kernel)
def c1056bounds : List (ℕ × ℕ) := [(2924,487),(2994,500),(3084,512),(3158,528),(3240,540),(3320,550),(3336,554),(3348,558),(3390,563),(3392,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3901,637)]
def c1056tree : CapTree := (.slab .leaf .leaf)
theorem c1056 : PaidIndex 32 1056 := by
  have sub : c1056bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1056bounds.Sublist Caps113u1.bounds)
  exact c1056tree.paid (domain := p113.wheel) (blocks := c1056bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1056 (by decide +kernel)
def c1057bounds : List (ℕ × ℕ) := [(2808,472),(2880,482),(2960,494),(3054,508),(3150,524),(3186,533),(3216,537),(3246,541),(3260,542),(3274,544),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3763,617)]
def c1057tree : CapTree := (.slab .leaf .leaf)
theorem c1057 : PaidIndex 32 1057 := by
  have sub : c1057bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1057bounds.Sublist Caps113u1.bounds)
  exact c1057tree.paid (domain := p113.wheel) (blocks := c1057bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1057 (by decide +kernel)
def c1058bounds : List (ℕ × ℕ) := [(2670,451),(2680,453),(2686,454),(2690,455),(2694,456),(2702,457),(2712,458),(2722,460),(2740,462),(2762,465),(2780,468),(2802,471),(2826,475),(2846,479),(2882,483),(2934,489),(2986,498),(3034,506),(3102,515),(3152,526),(3210,535),(3276,544),(3347,556),(3422,568),(3516,580),(3620,596),(3630,597)]
def c1058tree : CapTree := .leaf
theorem c1058 : PaidIndex 32 1058 := by
  have sub : c1058bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1058bounds.Sublist Caps113u1.bounds)
  exact c1058tree.paid (domain := p113.wheel) (blocks := c1058bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1058 (by decide +kernel)
def c1059bounds : List (ℕ × ℕ) := [(2586,437),(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3502,577)]
def c1059tree : CapTree := .leaf
theorem c1059 : PaidIndex 32 1059 := by
  have sub : c1059bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1059bounds.Sublist Caps113u1.bounds)
  exact c1059tree.paid (domain := p113.wheel) (blocks := c1059bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1059 (by decide +kernel)
def c1060bounds : List (ℕ × ℕ) := [(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3378,563)]
def c1060tree : CapTree := .leaf
theorem c1060 : PaidIndex 32 1060 := by
  have sub : c1060bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1060bounds.Sublist Caps113u1.bounds)
  exact c1060tree.paid (domain := p113.wheel) (blocks := c1060bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1060 (by decide +kernel)
def c1061bounds : List (ℕ × ℕ) := [(2430,409),(2456,415),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3258,542)]
def c1061tree : CapTree := .leaf
theorem c1061 : PaidIndex 32 1061 := by
  have sub : c1061bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1061bounds.Sublist Caps113u1.bounds)
  exact c1061tree.paid (domain := p113.wheel) (blocks := c1061bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1061 (by decide +kernel)
def c1062bounds : List (ℕ × ℕ) := [(2330,396),(2352,399),(2376,403),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3143,524)]
def c1062tree : CapTree := .leaf
theorem c1062 : PaidIndex 32 1062 := by
  have sub : c1062bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1062bounds.Sublist Caps113u1.bounds)
  exact c1062tree.paid (domain := p113.wheel) (blocks := c1062bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1062 (by decide +kernel)
def c1063bounds : List (ℕ × ℕ) := [(2252,384),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2982,496),(3031,506)]
def c1063tree : CapTree := .leaf
theorem c1063 : PaidIndex 32 1063 := by
  have sub : c1063bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1063bounds.Sublist Caps113u1.bounds)
  exact c1063tree.paid (domain := p113.wheel) (blocks := c1063bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1063 (by decide +kernel)
def c1064bounds : List (ℕ × ℕ) := [(2198,378),(2256,385),(2326,395),(2410,408),(2484,422),(2492,424),(2528,429),(2555,433),(2568,435),(2604,442),(2644,448),(2690,455),(2746,463),(2816,473),(2906,485),(2924,487)]
def c1064tree : CapTree := (.slab .leaf .leaf)
theorem c1064 : PaidIndex 32 1064 := by
  have sub : c1064bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1064bounds.Sublist Caps113u1.bounds)
  exact c1064tree.paid (domain := p113.wheel) (blocks := c1064bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1064 (by decide +kernel)
def c1065bounds : List (ℕ × ℕ) := [(2126,366),(2178,374),(2246,383),(2326,395),(2430,409),(2440,411),(2467,418),(2484,422),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2821,475)]
def c1065tree : CapTree := (.slab .leaf .leaf)
theorem c1065 : PaidIndex 32 1065 := by
  have sub : c1065bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1065bounds.Sublist Caps113u1.bounds)
  exact c1065tree.paid (domain := p113.wheel) (blocks := c1065bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1065 (by decide +kernel)
def c1066bounds : List (ℕ × ℕ) := [(2072,359),(2120,365),(2178,374),(2252,384),(2336,397),(2376,403),(2381,405),(2444,412),(2490,423),(2536,431),(2594,439),(2646,449),(2712,458),(2721,460)]
def c1066tree : CapTree := (.slab .leaf .leaf)
theorem c1066 : PaidIndex 32 1066 := by
  have sub : c1066bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1066bounds.Sublist Caps113u1.bounds)
  exact c1066tree.paid (domain := p113.wheel) (blocks := c1066bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1066 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1043, c1043⟩,⟨1044, c1044⟩,⟨1045, c1045⟩,⟨1046, c1046⟩,⟨1047, c1047⟩,⟨1048, c1048⟩,⟨1049, c1049⟩,⟨1050, c1050⟩,⟨1051, c1051⟩,⟨1052, c1052⟩,⟨1053, c1053⟩,⟨1054, c1054⟩,⟨1055, c1055⟩,⟨1056, c1056⟩,⟨1057, c1057⟩,⟨1058, c1058⟩,⟨1059, c1059⟩,⟨1060, c1060⟩,⟨1061, c1061⟩,⟨1062, c1062⟩,⟨1063, c1063⟩,⟨1064, c1064⟩,⟨1065, c1065⟩,⟨1066, c1066⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1067bounds : List (ℕ × ℕ) := [(2050,356),(2102,363),(2168,372),(2252,384),(2325,395),(2360,400),(2440,411),(2496,425),(2562,434),(2636,446),(2656,451)]
def c1067tree : CapTree := (.slab .leaf .leaf)
theorem c1067 : PaidIndex 32 1067 := by
  have sub : c1067bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1067bounds.Sublist Caps113u1.bounds)
  exact c1067tree.paid (domain := p113.wheel) (blocks := c1067bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1067 (by decide +kernel)
def c1068bounds : List (ℕ × ℕ) := [(1988,345),(2024,353),(2072,359),(2136,368),(2202,379),(2260,386),(2298,391),(2322,394),(2386,405),(2462,416),(2528,429),(2602,441),(2624,445)]
def c1068tree : CapTree := (.slab .leaf .leaf)
theorem c1068 : PaidIndex 32 1068 := by
  have sub : c1068bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1068bounds.Sublist Caps113u1.bounds)
  exact c1068tree.paid (domain := p113.wheel) (blocks := c1068bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1068 (by decide +kernel)
def c1069bounds : List (ℕ × ℕ) := [(1932,335),(1982,344),(2024,353),(2086,361),(2168,372),(2186,375),(2218,380),(2246,383),(2318,393),(2390,406),(2480,419),(2532,430)]
def c1069tree : CapTree := (.slab .leaf .leaf)
theorem c1069 : PaidIndex 32 1069 := by
  have sub : c1069bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1069bounds.Sublist Caps113u1.bounds)
  exact c1069tree.paid (domain := p113.wheel) (blocks := c1069bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1069 (by decide +kernel)
def c1070bounds : List (ℕ × ℕ) := [(1850,323),(1892,330),(1940,337),(1992,346),(2036,355),(2100,362),(2102,363),(2136,368),(2141,369),(2178,374),(2238,382),(2312,392),(2386,405),(2442,412)]
def c1070tree : CapTree := (.slab .leaf .leaf)
theorem c1070 : PaidIndex 32 1070 := by
  have sub : c1070bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1070bounds.Sublist Caps113u1.bounds)
  exact c1070tree.paid (domain := p113.wheel) (blocks := c1070bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1070 (by decide +kernel)
def c1071bounds : List (ℕ × ℕ) := [(1784,313),(1824,319),(1872,326),(1932,335),(1988,345),(2010,350),(2024,353),(2036,355),(2060,357),(2066,359),(2100,362),(2148,369),(2194,377),(2256,385),(2330,396),(2355,400)]
def c1071tree : CapTree := (.slab .leaf .leaf)
theorem c1071 : PaidIndex 32 1071 := by
  have sub : c1071bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1071bounds.Sublist Caps113u1.bounds)
  exact c1071tree.paid (domain := p113.wheel) (blocks := c1071bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1071 (by decide +kernel)
def c1072bounds : List (ℕ × ℕ) := [(1730,302),(1770,309),(1812,316),(1854,324),(1896,331),(1944,338),(1956,339),(1962,341),(1982,344),(1995,348),(2000,348),(2016,351),(2034,354),(2060,357),(2100,362),(2148,369),(2194,377),(2256,385),(2272,387)]
def c1072tree : CapTree := (.slab .leaf .leaf)
theorem c1072 : PaidIndex 32 1072 := by
  have sub : c1072bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1072bounds.Sublist Caps113u1.bounds)
  exact c1072tree.paid (domain := p113.wheel) (blocks := c1072bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1072 (by decide +kernel)
def c1073bounds : List (ℕ × ℕ) := [(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1892,330),(1902,333),(1925,335),(1932,335),(1958,340),(1982,344),(2004,349),(2024,353),(2050,356),(2086,361),(2132,367),(2186,375),(2192,377)]
def c1073tree : CapTree := (.slab .leaf .leaf)
theorem c1073 : PaidIndex 32 1073 := by
  have sub : c1073bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps113u1.bounds)
  exact c1073tree.paid (domain := p113.wheel) (blocks := c1073bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(1652,290),(1696,297),(1750,305),(1806,315),(1854,324),(1858,325),(1876,327),(1896,331),(1932,335),(1962,341),(1992,346),(2020,352),(2060,357),(2114,364)]
def c1074tree : CapTree := (.slab .leaf .leaf)
theorem c1074 : PaidIndex 32 1074 := by
  have sub : c1074bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps113u1.bounds)
  exact c1074tree.paid (domain := p113.wheel) (blocks := c1074bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(1606,284),(1650,289),(1696,297),(1750,305),(1806,315),(1816,317),(1830,321),(1836,323),(1850,323),(1876,327),(1898,332),(1932,335),(1966,342),(2000,348),(2034,354),(2076,360),(2089,362)]
def c1075tree : CapTree := (.slab .leaf .leaf)
theorem c1075 : PaidIndex 32 1075 := by
  have sub : c1075bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps113u1.bounds)
  exact c1075tree.paid (domain := p113.wheel) (blocks := c1075bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(1552,275),(1580,280),(1610,285),(1652,290),(1700,298),(1760,307),(1782,312),(1794,314),(1812,316),(1830,321),(1854,324),(1882,328),(1902,333),(1940,337),(1982,344),(2016,351),(2039,356)]
def c1076tree : CapTree := (.slab .leaf .leaf)
theorem c1076 : PaidIndex 32 1076 := by
  have sub : c1076bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps113u1.bounds)
  exact c1076tree.paid (domain := p113.wheel) (blocks := c1076bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(1502,263),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1967,343)]
def c1077tree : CapTree := .leaf
theorem c1077 : PaidIndex 32 1077 := by
  have sub : c1077bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps113u1.bounds)
  exact c1077tree.paid (domain := p113.wheel) (blocks := c1077bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1897,332)]
def c1078tree : CapTree := .leaf
theorem c1078 : PaidIndex 32 1078 := by
  have sub : c1078bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps113u1.bounds)
  exact c1078tree.paid (domain := p113.wheel) (blocks := c1078bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1830,321)]
def c1079tree : CapTree := .leaf
theorem c1079 : PaidIndex 32 1079 := by
  have sub : c1079bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps113u1.bounds)
  exact c1079tree.paid (domain := p113.wheel) (blocks := c1079bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1079 (by decide +kernel)
def c1080bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1765,309)]
def c1080tree : CapTree := .leaf
theorem c1080 : PaidIndex 32 1080 := by
  have sub : c1080bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps113u1.bounds)
  exact c1080tree.paid (domain := p113.wheel) (blocks := c1080bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(1314,229),(1346,235),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1703,299)]
def c1081tree : CapTree := .leaf
theorem c1081 : PaidIndex 32 1081 := by
  have sub : c1081bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps113u1.bounds)
  exact c1081tree.paid (domain := p113.wheel) (blocks := c1081bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(1266,222),(1302,227),(1344,234),(1376,241),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1643,289)]
def c1082tree : CapTree := .leaf
theorem c1082 : PaidIndex 32 1082 := by
  have sub : c1082bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps113u1.bounds)
  exact c1082tree.paid (domain := p113.wheel) (blocks := c1082bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(1220,215),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1585,282)]
def c1083tree : CapTree := .leaf
theorem c1083 : PaidIndex 32 1083 := by
  have sub : c1083bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps113u1.bounds)
  exact c1083tree.paid (domain := p113.wheel) (blocks := c1083bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(1186,208),(1218,214),(1248,219),(1284,225),(1322,231),(1362,237),(1404,245),(1456,253),(1500,262),(1528,266)]
def c1084tree : CapTree := .leaf
theorem c1084 : PaidIndex 32 1084 := by
  have sub : c1084bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps113u1.bounds)
  exact c1084tree.paid (domain := p113.wheel) (blocks := c1084bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1474,257)]
def c1085tree : CapTree := .leaf
theorem c1085 : PaidIndex 32 1085 := by
  have sub : c1085bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps113u1.bounds)
  exact c1085tree.paid (domain := p113.wheel) (blocks := c1085bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1085 (by decide +kernel)
def c1086bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1422,248)]
def c1086tree : CapTree := .leaf
theorem c1086 : PaidIndex 32 1086 := by
  have sub : c1086bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps113u1.bounds)
  exact c1086tree.paid (domain := p113.wheel) (blocks := c1086bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(1056,188),(1080,191),(1106,195),(1130,200),(1164,205),(1200,211),(1232,217),(1268,223),(1320,230),(1364,239),(1372,241)]
def c1087tree : CapTree := .leaf
theorem c1087 : PaidIndex 32 1087 := by
  have sub : c1087bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps113u1.bounds)
  exact c1087tree.paid (domain := p113.wheel) (blocks := c1087bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(1026,184),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1323,232)]
def c1088tree : CapTree := .leaf
theorem c1088 : PaidIndex 32 1088 := by
  have sub : c1088bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps113u1.bounds)
  exact c1088tree.paid (domain := p113.wheel) (blocks := c1088bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(1020,182),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1292,227)]
def c1089tree : CapTree := .leaf
theorem c1089 : PaidIndex 32 1089 := by
  have sub : c1089bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps113u1.bounds)
  exact c1089tree.paid (domain := p113.wheel) (blocks := c1089bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(990,176),(1010,180),(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1276,224)]
def c1090tree : CapTree := .leaf
theorem c1090 : PaidIndex 32 1090 := by
  have sub : c1090bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps113u1.bounds)
  exact c1090tree.paid (domain := p113.wheel) (blocks := c1090bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1090 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1067, c1067⟩,⟨1068, c1068⟩,⟨1069, c1069⟩,⟨1070, c1070⟩,⟨1071, c1071⟩,⟨1072, c1072⟩,⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩,⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩,⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1091bounds : List (ℕ × ℕ) := [(960,171),(980,175),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1148,203),(1190,209),(1231,217)]
def c1091tree : CapTree := .leaf
theorem c1091 : PaidIndex 32 1091 := by
  have sub : c1091bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps113u1.bounds)
  exact c1091tree.paid (domain := p113.wheel) (blocks := c1091bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1188,209)]
def c1092tree : CapTree := .leaf
theorem c1092 : PaidIndex 32 1092 := by
  have sub : c1092bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps113u1.bounds)
  exact c1092tree.paid (domain := p113.wheel) (blocks := c1092bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1146,203)]
def c1093tree : CapTree := .leaf
theorem c1093 : PaidIndex 32 1093 := by
  have sub : c1093bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps113u1.bounds)
  exact c1093tree.paid (domain := p113.wheel) (blocks := c1093bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1105,195)]
def c1094tree : CapTree := .leaf
theorem c1094 : PaidIndex 32 1094 := by
  have sub : c1094bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps113u1.bounds)
  exact c1094tree.paid (domain := p113.wheel) (blocks := c1094bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1094 (by decide +kernel)
def c1095bounds : List (ℕ × ℕ) := [(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1066,189)]
def c1095tree : CapTree := .leaf
theorem c1095 : PaidIndex 32 1095 := by
  have sub : c1095bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps113u1.bounds)
  exact c1095tree.paid (domain := p113.wheel) (blocks := c1095bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1028,185)]
def c1096tree : CapTree := .leaf
theorem c1096 : PaidIndex 32 1096 := by
  have sub : c1096bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps113u1.bounds)
  exact c1096tree.paid (domain := p113.wheel) (blocks := c1096bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1096 (by decide +kernel)
def c1097bounds : List (ℕ × ℕ) := [(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1016,181)]
def c1097tree : CapTree := .leaf
theorem c1097 : PaidIndex 32 1097 := by
  have sub : c1097bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps113u1.bounds)
  exact c1097tree.paid (domain := p113.wheel) (blocks := c1097bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(992,177)]
def c1098tree : CapTree := .leaf
theorem c1098 : PaidIndex 32 1098 := by
  have sub : c1098bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps113u1.bounds)
  exact c1098tree.paid (domain := p113.wheel) (blocks := c1098bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(957,171)]
def c1099tree : CapTree := .leaf
theorem c1099 : PaidIndex 32 1099 := by
  have sub : c1099bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps113u1.bounds)
  exact c1099tree.paid (domain := p113.wheel) (blocks := c1099bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(923,166)]
def c1100tree : CapTree := .leaf
theorem c1100 : PaidIndex 32 1100 := by
  have sub : c1100bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps113u1.bounds)
  exact c1100tree.paid (domain := p113.wheel) (blocks := c1100bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(848,154),(872,158),(890,161)]
def c1101tree : CapTree := .leaf
theorem c1101 : PaidIndex 32 1101 := by
  have sub : c1101bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps113u1.bounds)
  exact c1101tree.paid (domain := p113.wheel) (blocks := c1101bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(859,156)]
def c1102tree : CapTree := .leaf
theorem c1102 : PaidIndex 32 1102 := by
  have sub : c1102bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps113u1.bounds)
  exact c1102tree.paid (domain := p113.wheel) (blocks := c1102bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(828,151)]
def c1103tree : CapTree := .leaf
theorem c1103 : PaidIndex 32 1103 := by
  have sub : c1103bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps113u1.bounds)
  exact c1103tree.paid (domain := p113.wheel) (blocks := c1103bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1103 (by decide +kernel)
def c1104bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(799,145)]
def c1104tree : CapTree := .leaf
theorem c1104 : PaidIndex 32 1104 := by
  have sub : c1104bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps113u1.bounds)
  exact c1104tree.paid (domain := p113.wheel) (blocks := c1104bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(771,142)]
def c1105tree : CapTree := .leaf
theorem c1105 : PaidIndex 32 1105 := by
  have sub : c1105bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps113u1.bounds)
  exact c1105tree.paid (domain := p113.wheel) (blocks := c1105bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(648,119),(660,122),(672,124),(686,127),(702,129),(720,132),(743,136)]
def c1106tree : CapTree := .leaf
theorem c1106 : PaidIndex 32 1106 := by
  have sub : c1106bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps113u1.bounds)
  exact c1106tree.paid (domain := p113.wheel) (blocks := c1106bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(717,132)]
def c1107tree : CapTree := .leaf
theorem c1107 : PaidIndex 32 1107 := by
  have sub : c1107bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps113u1.bounds)
  exact c1107tree.paid (domain := p113.wheel) (blocks := c1107bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(546,102),(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128)]
def c1108tree : CapTree := .leaf
theorem c1108 : PaidIndex 32 1108 := by
  have sub : c1108bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps113u1.bounds)
  exact c1108tree.paid (domain := p113.wheel) (blocks := c1108bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(667,124)]
def c1109tree : CapTree := .leaf
theorem c1109 : PaidIndex 32 1109 := by
  have sub : c1109bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps113u1.bounds)
  exact c1109tree.paid (domain := p113.wheel) (blocks := c1109bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1109 (by decide +kernel)
def c1110bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(644,119)]
def c1110tree : CapTree := .leaf
theorem c1110 : PaidIndex 32 1110 := by
  have sub : c1110bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps113u1.bounds)
  exact c1110tree.paid (domain := p113.wheel) (blocks := c1110bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(628,116)]
def c1111tree : CapTree := .leaf
theorem c1111 : PaidIndex 32 1111 := by
  have sub : c1111bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps113u1.bounds)
  exact c1111tree.paid (domain := p113.wheel) (blocks := c1111bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(518,98),(524,99),(534,100),(546,102),(554,104),(564,106),(576,108),(594,110),(612,114),(621,116)]
def c1112tree : CapTree := .leaf
theorem c1112 : PaidIndex 32 1112 := by
  have sub : c1112bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps113u1.bounds)
  exact c1112tree.paid (domain := p113.wheel) (blocks := c1112bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(599,112)]
def c1113tree : CapTree := .leaf
theorem c1113 : PaidIndex 32 1113 := by
  have sub : c1113bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps113u1.bounds)
  exact c1113tree.paid (domain := p113.wheel) (blocks := c1113bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(578,109)]
def c1114tree : CapTree := .leaf
theorem c1114 : PaidIndex 32 1114 := by
  have sub : c1114bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps113u1.bounds)
  exact c1114tree.paid (domain := p113.wheel) (blocks := c1114bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1114 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩,⟨1095, c1095⟩,⟨1096, c1096⟩,⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩,⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩,⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1115bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(557,105)]
def c1115tree : CapTree := .leaf
theorem c1115 : PaidIndex 32 1115 := by
  have sub : c1115bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps113u1.bounds)
  exact c1115tree.paid (domain := p113.wheel) (blocks := c1115bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(538,101)]
def c1116tree : CapTree := .leaf
theorem c1116 : PaidIndex 32 1116 := by
  have sub : c1116bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps113u1.bounds)
  exact c1116tree.paid (domain := p113.wheel) (blocks := c1116bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(519,99)]
def c1117tree : CapTree := .leaf
theorem c1117 : PaidIndex 32 1117 := by
  have sub : c1117bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps113u1.bounds)
  exact c1117tree.paid (domain := p113.wheel) (blocks := c1117bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(500,94)]
def c1118tree : CapTree := .leaf
theorem c1118 : PaidIndex 32 1118 := by
  have sub : c1118bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps113u1.bounds)
  exact c1118tree.paid (domain := p113.wheel) (blocks := c1118bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1118 (by decide +kernel)
def c1119bounds : List (ℕ × ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(494,94)]
def c1119tree : CapTree := .leaf
theorem c1119 : PaidIndex 32 1119 := by
  have sub : c1119bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps113u1.bounds)
  exact c1119tree.paid (domain := p113.wheel) (blocks := c1119bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(483,93)]
def c1120tree : CapTree := .leaf
theorem c1120 : PaidIndex 32 1120 := by
  have sub : c1120bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps113u1.bounds)
  exact c1120tree.paid (domain := p113.wheel) (blocks := c1120bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1120 (by decide +kernel)
def c1121bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(465,89)]
def c1121tree : CapTree := .leaf
theorem c1121 : PaidIndex 32 1121 := by
  have sub : c1121bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps113u1.bounds)
  exact c1121tree.paid (domain := p113.wheel) (blocks := c1121bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(449,86)]
def c1122tree : CapTree := .leaf
theorem c1122 : PaidIndex 32 1122 := by
  have sub : c1122bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps113u1.bounds)
  exact c1122tree.paid (domain := p113.wheel) (blocks := c1122bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(433,83)]
def c1123tree : CapTree := .leaf
theorem c1123 : PaidIndex 32 1123 := by
  have sub : c1123bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps113u1.bounds)
  exact c1123tree.paid (domain := p113.wheel) (blocks := c1123bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(418,79)]
def c1124tree : CapTree := .leaf
theorem c1124 : PaidIndex 32 1124 := by
  have sub : c1124bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps113u1.bounds)
  exact c1124tree.paid (domain := p113.wheel) (blocks := c1124bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(403,78)]
def c1125tree : CapTree := .leaf
theorem c1125 : PaidIndex 32 1125 := by
  have sub : c1125bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps113u1.bounds)
  exact c1125tree.paid (domain := p113.wheel) (blocks := c1125bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(389,74)]
def c1126tree : CapTree := .leaf
theorem c1126 : PaidIndex 32 1126 := by
  have sub : c1126bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps113u1.bounds)
  exact c1126tree.paid (domain := p113.wheel) (blocks := c1126bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(375,72)]
def c1127tree : CapTree := .leaf
theorem c1127 : PaidIndex 32 1127 := by
  have sub : c1127bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps113u1.bounds)
  exact c1127tree.paid (domain := p113.wheel) (blocks := c1127bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1127 (by decide +kernel)
def c1128bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69)]
def c1128tree : CapTree := .leaf
theorem c1128 : PaidIndex 32 1128 := by
  have sub : c1128bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps113u1.bounds)
  exact c1128tree.paid (domain := p113.wheel) (blocks := c1128bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(349,67)]
def c1129tree : CapTree := .leaf
theorem c1129 : PaidIndex 32 1129 := by
  have sub : c1129bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps113u1.bounds)
  exact c1129tree.paid (domain := p113.wheel) (blocks := c1129bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(337,66)]
def c1130tree : CapTree := .leaf
theorem c1130 : PaidIndex 32 1130 := by
  have sub : c1130bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps113u1.bounds)
  exact c1130tree.paid (domain := p113.wheel) (blocks := c1130bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(325,64)]
def c1131tree : CapTree := .leaf
theorem c1131 : PaidIndex 32 1131 := by
  have sub : c1131bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps113u1.bounds)
  exact c1131tree.paid (domain := p113.wheel) (blocks := c1131bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(313,62)]
def c1132tree : CapTree := .leaf
theorem c1132 : PaidIndex 32 1132 := by
  have sub : c1132bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps113u1.bounds)
  exact c1132tree.paid (domain := p113.wheel) (blocks := c1132bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(306,61)]
def c1133tree : CapTree := .leaf
theorem c1133 : PaidIndex 32 1133 := by
  have sub : c1133bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps113u1.bounds)
  exact c1133tree.paid (domain := p113.wheel) (blocks := c1133bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1133 (by decide +kernel)
def c1134bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(302,60)]
def c1134tree : CapTree := .leaf
theorem c1134 : PaidIndex 32 1134 := by
  have sub : c1134bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps113u1.bounds)
  exact c1134tree.paid (domain := p113.wheel) (blocks := c1134bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(292,58)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 32 1135 := by
  have sub : c1135bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps113u1.bounds)
  exact c1135tree.paid (domain := p113.wheel) (blocks := c1135bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(281,57)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 32 1136 := by
  have sub : c1136bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps113u1.bounds)
  exact c1136tree.paid (domain := p113.wheel) (blocks := c1136bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(271,55)]
def c1137tree : CapTree := .leaf
theorem c1137 : PaidIndex 32 1137 := by
  have sub : c1137bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps113u1.bounds)
  exact c1137tree.paid (domain := p113.wheel) (blocks := c1137bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(262,53)]
def c1138tree : CapTree := .leaf
theorem c1138 : PaidIndex 32 1138 := by
  have sub : c1138bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps113u1.bounds)
  exact c1138tree.paid (domain := p113.wheel) (blocks := c1138bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1138 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩,⟨1119, c1119⟩,⟨1120, c1120⟩,⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩,⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩,⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1139bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(252,51)]
def c1139tree : CapTree := .leaf
theorem c1139 : PaidIndex 32 1139 := by
  have sub : c1139bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps113u1.bounds)
  exact c1139tree.paid (domain := p113.wheel) (blocks := c1139bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(244,50)]
def c1140tree : CapTree := .leaf
theorem c1140 : PaidIndex 32 1140 := by
  have sub : c1140bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps113u1.bounds)
  exact c1140tree.paid (domain := p113.wheel) (blocks := c1140bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(241,49)]
def c1141tree : CapTree := .leaf
theorem c1141 : PaidIndex 32 1141 := by
  have sub : c1141bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps113u1.bounds)
  exact c1141tree.paid (domain := p113.wheel) (blocks := c1141bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(235,48)]
def c1142tree : CapTree := .leaf
theorem c1142 : PaidIndex 32 1142 := by
  have sub : c1142bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps113u1.bounds)
  exact c1142tree.paid (domain := p113.wheel) (blocks := c1142bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1142 (by decide +kernel)
def c1143bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(227,47)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 32 1143 := by
  have sub : c1143bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps113u1.bounds)
  exact c1143tree.paid (domain := p113.wheel) (blocks := c1143bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(219,47)]
def c1144tree : CapTree := .leaf
theorem c1144 : PaidIndex 32 1144 := by
  have sub : c1144bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps113u1.bounds)
  exact c1144tree.paid (domain := p113.wheel) (blocks := c1144bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1144 (by decide +kernel)
def c1145bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(211,44)]
def c1145tree : CapTree := .leaf
theorem c1145 : PaidIndex 32 1145 := by
  have sub : c1145bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps113u1.bounds)
  exact c1145tree.paid (domain := p113.wheel) (blocks := c1145bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(203,43)]
def c1146tree : CapTree := .leaf
theorem c1146 : PaidIndex 32 1146 := by
  have sub : c1146bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps113u1.bounds)
  exact c1146tree.paid (domain := p113.wheel) (blocks := c1146bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41)]
def c1147tree : CapTree := .leaf
theorem c1147 : PaidIndex 32 1147 := by
  have sub : c1147bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps113u1.bounds)
  exact c1147tree.paid (domain := p113.wheel) (blocks := c1147bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(189,41)]
def c1148tree : CapTree := .leaf
theorem c1148 : PaidIndex 32 1148 := by
  have sub : c1148bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps113u1.bounds)
  exact c1148tree.paid (domain := p113.wheel) (blocks := c1148bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(183,39)]
def c1149tree : CapTree := .leaf
theorem c1149 : PaidIndex 32 1149 := by
  have sub : c1149bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps113u1.bounds)
  exact c1149tree.paid (domain := p113.wheel) (blocks := c1149bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37)]
def c1150tree : CapTree := .leaf
theorem c1150 : PaidIndex 32 1150 := by
  have sub : c1150bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps113u1.bounds)
  exact c1150tree.paid (domain := p113.wheel) (blocks := c1150bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(170,37)]
def c1151tree : CapTree := .leaf
theorem c1151 : PaidIndex 32 1151 := by
  have sub : c1151bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps113u1.bounds)
  exact c1151tree.paid (domain := p113.wheel) (blocks := c1151bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1151 (by decide +kernel)
def c1152bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(164,36)]
def c1152tree : CapTree := .leaf
theorem c1152 : PaidIndex 32 1152 := by
  have sub : c1152bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps113u1.bounds)
  exact c1152tree.paid (domain := p113.wheel) (blocks := c1152bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1152 (by decide +kernel)
def c1153bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34)]
def c1153tree : CapTree := .leaf
theorem c1153 : PaidIndex 32 1153 := by
  have sub : c1153bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1153bounds.Sublist Caps113u1.bounds)
  exact c1153tree.paid (domain := p113.wheel) (blocks := c1153bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1153 (by decide +kernel)
def c1154bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(153,33)]
def c1154tree : CapTree := .leaf
theorem c1154 : PaidIndex 32 1154 := by
  have sub : c1154bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1154bounds.Sublist Caps113u1.bounds)
  exact c1154tree.paid (domain := p113.wheel) (blocks := c1154bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1154 (by decide +kernel)
def c1155bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(149,32)]
def c1155tree : CapTree := .leaf
theorem c1155 : PaidIndex 32 1155 := by
  have sub : c1155bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1155bounds.Sublist Caps113u1.bounds)
  exact c1155tree.paid (domain := p113.wheel) (blocks := c1155bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1155 (by decide +kernel)
def c1156bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(147,32)]
def c1156tree : CapTree := .leaf
theorem c1156 : PaidIndex 32 1156 := by
  have sub : c1156bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1156bounds.Sublist Caps113u1.bounds)
  exact c1156tree.paid (domain := p113.wheel) (blocks := c1156bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1156 (by decide +kernel)
def c1157bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(142,31)]
def c1157tree : CapTree := .leaf
theorem c1157 : PaidIndex 32 1157 := by
  have sub : c1157bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1157bounds.Sublist Caps113u1.bounds)
  exact c1157tree.paid (domain := p113.wheel) (blocks := c1157bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1157 (by decide +kernel)
def c1158bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(137,30)]
def c1158tree : CapTree := .leaf
theorem c1158 : PaidIndex 32 1158 := by
  have sub : c1158bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1158bounds.Sublist Caps113u1.bounds)
  exact c1158tree.paid (domain := p113.wheel) (blocks := c1158bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1158 (by decide +kernel)
def c1159bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(132,29)]
def c1159tree : CapTree := .leaf
theorem c1159 : PaidIndex 32 1159 := by
  have sub : c1159bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1159bounds.Sublist Caps113u1.bounds)
  exact c1159tree.paid (domain := p113.wheel) (blocks := c1159bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1159 (by decide +kernel)
def c1160bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(128,28)]
def c1160tree : CapTree := .leaf
theorem c1160 : PaidIndex 32 1160 := by
  have sub : c1160bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1160bounds.Sublist Caps113u1.bounds)
  exact c1160tree.paid (domain := p113.wheel) (blocks := c1160bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1160 (by decide +kernel)
def c1161bounds : List (ℕ × ℕ) := [(110,24),(120,26),(123,27)]
def c1161tree : CapTree := .leaf
theorem c1161 : PaidIndex 32 1161 := by
  have sub : c1161bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1161bounds.Sublist Caps113u1.bounds)
  exact c1161tree.paid (domain := p113.wheel) (blocks := c1161bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1161 (by decide +kernel)
def c1162bounds : List (ℕ × ℕ) := [(110,24),(119,26)]
def c1162tree : CapTree := .leaf
theorem c1162 : PaidIndex 32 1162 := by
  have sub : c1162bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1162bounds.Sublist Caps113u1.bounds)
  exact c1162tree.paid (domain := p113.wheel) (blocks := c1162bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1162 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩,⟨1143, c1143⟩,⟨1144, c1144⟩,⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩,⟨1152, c1152⟩,⟨1153, c1153⟩,⟨1154, c1154⟩,⟨1155, c1155⟩,⟨1156, c1156⟩,⟨1157, c1157⟩,⟨1158, c1158⟩,⟨1159, c1159⟩,⟨1160, c1160⟩,⟨1161, c1161⟩,⟨1162, c1162⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part07
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow32Part08
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1163bounds : List (ℕ × ℕ) := [(100,23),(110,24),(117,26)]
def c1163tree : CapTree := .leaf
theorem c1163 : PaidIndex 32 1163 := by
  have sub : c1163bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1163bounds.Sublist Caps113u1.bounds)
  exact c1163tree.paid (domain := p113.wheel) (blocks := c1163bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1163 (by decide +kernel)
def c1164bounds : List (ℕ × ℕ) := [(100,23),(110,24),(114,25)]
def c1164tree : CapTree := .leaf
theorem c1164 : PaidIndex 32 1164 := by
  have sub : c1164bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1164bounds.Sublist Caps113u1.bounds)
  exact c1164tree.paid (domain := p113.wheel) (blocks := c1164bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1164 (by decide +kernel)
def c1165bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24)]
def c1165tree : CapTree := .leaf
theorem c1165 : PaidIndex 32 1165 := by
  have sub : c1165bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1165bounds.Sublist Caps113u1.bounds)
  exact c1165tree.paid (domain := p113.wheel) (blocks := c1165bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1165 (by decide +kernel)
def c1166bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(107,24)]
def c1166tree : CapTree := .leaf
theorem c1166 : PaidIndex 32 1166 := by
  have sub : c1166bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1166bounds.Sublist Caps113u1.bounds)
  exact c1166tree.paid (domain := p113.wheel) (blocks := c1166bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1166 (by decide +kernel)
def c1167bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(103,24)]
def c1167tree : CapTree := .leaf
theorem c1167 : PaidIndex 32 1167 := by
  have sub : c1167bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1167bounds.Sublist Caps113u1.bounds)
  exact c1167tree.paid (domain := p113.wheel) (blocks := c1167bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1167 (by decide +kernel)
def c1232bounds : List (ℕ × ℕ) := [(12,4),(13,5)]
def c1232tree : CapTree := (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut .leaf (.slab .leaf .leaf))))) .leaf) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf)))) .leaf))
theorem c1232 : PaidIndex 32 1232 := by
  have sub : c1232bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1232bounds.Sublist Caps113u1.bounds)
  exact c1232tree.paid (domain := p113.wheel) (blocks := c1232bounds) (fun c h => Caps113u1.sound c (sub h)) 32 1232 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 32 j } := [⟨1163, c1163⟩,⟨1164, c1164⟩,⟨1165, c1165⟩,⟨1166, c1166⟩,⟨1167, c1167⟩,⟨1232, c1232⟩]
def batch : PaidBatch 32 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 6 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow32Part08

namespace LegendreP2.Proofs.H25.Wheel32
def batch : PaidBatch 32 := LayerRow32.batch |>.merge WheelTables.WheelRow32Part00.batch |>.merge WheelTables.WheelRow32Part01.batch |>.merge WheelTables.WheelRow32Part02.batch |>.merge WheelTables.WheelRow32Part03.batch |>.merge WheelTables.WheelRow32Part04.batch |>.merge WheelTables.WheelRow32Part05.batch |>.merge WheelTables.WheelRow32Part06.batch |>.merge WheelTables.WheelRow32Part07.batch |>.merge WheelTables.WheelRow32Part08.batch
def slots : List ℕ := [971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1232, 1240, 1241, 1242, 1243, 1244, 1250, 1251, 1252, 1253]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 32 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 207 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel32
