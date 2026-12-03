import CapsGroup113
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1047bounds : List (ℕ × ℕ) := [(58950,8074),(59775,8181),(60750,8296),(61815,8431),(63015,8580),(64230,8745),(65625,8914),(66960,9083),(67155,9107),(67755,9180),(68565,9290),(68775,9321),(68940,9340),(69450,9401),(70515,9523),(71730,9669),(72990,9834),(74295,10009),(75780,10188),(77430,10391),(78510,10519)]
def c1047tree : CapTree := (.slab .leaf .leaf)
theorem c1047 : PaidIndex 36 1047 := by
  have sub : c1047bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1047bounds.Sublist Caps113u15.bounds)
  exact c1047tree.paid (domain := p113.wheel) (blocks := c1047bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1047 (by decide +kernel)
def c1048bounds : List (ℕ × ℕ) := [(56640,7777),(57375,7873),(58230,7976),(59085,8093),(60000,8213),(61080,8339),(62370,8491),(63660,8668),(64215,8742),(64800,8820),(65040,8850),(65460,8899),(66210,8991),(66240,8995),(67035,9094),(67965,9207),(68910,9333),(69975,9463),(71190,9610),(72570,9777),(74010,9967),(75405,10148)]
def c1048tree : CapTree := (.slab .leaf .leaf)
theorem c1048 : PaidIndex 36 1048 := by
  have sub : c1048bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1048bounds.Sublist Caps113u15.bounds)
  exact c1048tree.paid (domain := p113.wheel) (blocks := c1048bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1048 (by decide +kernel)
def c1049bounds : List (ℕ × ℕ) := [(55020,7580),(55605,7654),(56205,7734),(56955,7819),(57780,7923),(58650,8038),(59580,8156),(60645,8289),(61860,8436),(62565,8521),(63120,8599),(63135,8606),(63660,8668),(63690,8674),(64290,8752),(64890,8834),(65640,8916),(66465,9022),(67380,9135),(68310,9261),(69360,9387),(70560,9531),(71985,9699),(72435,9759)]
def c1049tree : CapTree := (.slab .leaf .leaf)
theorem c1049 : PaidIndex 36 1049 := by
  have sub : c1049bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1049bounds.Sublist Caps113u15.bounds)
  exact c1049tree.paid (domain := p113.wheel) (blocks := c1049bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1049 (by decide +kernel)
def c1050bounds : List (ℕ × ℕ) := [(54270,7494),(54870,7560),(55500,7644),(56205,7734),(57030,7832),(57960,7945),(58950,8074),(60000,8213),(61170,8358),(61710,8421),(61995,8460),(62415,8496),(63090,8592),(63780,8685),(64560,8778),(65400,8888),(66330,9003),(67365,9132),(68490,9273),(69720,9429),(70515,9523)]
def c1050tree : CapTree := (.slab .leaf .leaf)
theorem c1050 : PaidIndex 36 1050 := by
  have sub : c1050bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1050bounds.Sublist Caps113u15.bounds)
  exact c1050tree.paid (domain := p113.wheel) (blocks := c1050bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1050 (by decide +kernel)
def c1051bounds : List (ℕ × ℕ) := [(52320,7224),(52905,7308),(53505,7391),(54120,7473),(54870,7560),(55650,7662),(56520,7774),(57540,7894),(58650,8038),(59310,8114),(59805,8187),(59880,8194),(60345,8254),(60960,8327),(61185,8362),(61650,8411),(62505,8510),(63330,8627),(64200,8739),(65145,8861),(66210,8991),(67395,9139),(68670,9303),(69585,9421)]
def c1051tree : CapTree := (.slab .leaf .leaf)
theorem c1051 : PaidIndex 36 1051 := by
  have sub : c1051bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1051bounds.Sublist Caps113u15.bounds)
  exact c1051tree.paid (domain := p113.wheel) (blocks := c1051bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1051 (by decide +kernel)
def c1052bounds : List (ℕ × ℕ) := [(50070,6958),(50535,7005),(51015,7071),(51615,7139),(52305,7222),(52950,7317),(53655,7408),(54420,7509),(55245,7614),(56190,7731),(56880,7811),(57210,7861),(57675,7909),(58215,7974),(58425,8006),(58755,8048),(58800,8056),(59355,8123),(59955,8207),(60645,8289),(61455,8384),(62430,8497),(63345,8632),(64350,8758),(65445,8896),(66630,9049),(66840,9067)]
def c1052tree : CapTree := (.slab .leaf .leaf)
theorem c1052 : PaidIndex 36 1052 := by
  have sub : c1052bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1052bounds.Sublist Caps113u15.bounds)
  exact c1052tree.paid (domain := p113.wheel) (blocks := c1052bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1052 (by decide +kernel)
def c1053bounds : List (ℕ × ℕ) := [(48090,6695),(48390,6733),(48675,6778),(48915,6817),(49245,6852),(49650,6897),(50040,6953),(50550,7008),(51165,7080),(51825,7166),(52575,7259),(53340,7362),(54105,7472),(54450,7512),(54615,7535),(54840,7559),(54960,7577),(55080,7588),(55305,7622),(55605,7654),(55905,7696),(55920,7698),(56235,7737),(56505,7771),(56670,7782),(57075,7842),(57570,7898),(58185,7967),(58770,8050),(59430,8132),(60135,8224),(60930,8323),(61815,8431),(62865,8555),(63885,8699),(64200,8739)]
def c1053tree : CapTree := (.slab .leaf .leaf)
theorem c1053 : PaidIndex 36 1053 := by
  have sub : c1053bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1053bounds.Sublist Caps113u15.bounds)
  exact c1053tree.paid (domain := p113.wheel) (blocks := c1053bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1053 (by decide +kernel)
def c1054bounds : List (ℕ × ℕ) := [(46275,6454),(46620,6497),(46995,6546),(47325,6597),(47670,6645),(48075,6693),(48510,6747),(48885,6810),(49395,6863),(49890,6934),(50535,7005),(51315,7095),(52125,7205),(52380,7236),(52605,7266),(52815,7296),(52950,7317),(53070,7327),(53340,7362),(53580,7397),(53775,7433),(53790,7435),(54015,7460),(54255,7491),(54300,7501),(54540,7526),(54900,7566),(55245,7614),(55650,7662),(56070,7720),(56640,7777),(57180,7856),(57855,7931),(58530,8026),(59340,8119),(60195,8231),(61125,8349),(61665,8415)]
def c1054tree : CapTree := (.slab .leaf .leaf)
theorem c1054 : PaidIndex 36 1054 := by
  have sub : c1054bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1054bounds.Sublist Caps113u15.bounds)
  exact c1054tree.paid (domain := p113.wheel) (blocks := c1054bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1054 (by decide +kernel)
def c1055bounds : List (ℕ × ℕ) := [(44415,6218),(44655,6248),(44805,6281),(45030,6303),(45285,6334),(45600,6370),(45945,6413),(46320,6463),(46710,6516),(47130,6568),(47535,6630),(48045,6686),(48555,6758),(49065,6830),(49665,6902),(50280,6984),(50565,7011),(51000,7070),(51090,7073),(51540,7129),(51960,7185),(52140,7206),(52185,7211),(52800,7291),(53445,7382),(53730,7423),(54090,7468),(54120,7473),(54465,7516),(54900,7566),(54915,7570),(55440,7633),(55605,7654),(55965,7705),(56640,7777),(57360,7871),(58200,7970),(59040,8088),(59235,8112)]
def c1055tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1055 : PaidIndex 36 1055 := by
  have sub : c1055bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1055bounds.Sublist Caps113u15.bounds)
  exact c1055tree.paid (domain := p113.wheel) (blocks := c1055bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1055 (by decide +kernel)
def c1056bounds : List (ℕ × ℕ) := [(42570,5989),(42675,5999),(42780,6014),(42870,6025),(42975,6041),(43110,6056),(43230,6074),(43380,6092),(43515,6111),(43635,6130),(43830,6149),(44040,6176),(44310,6205),(44610,6244),(44910,6285),(45255,6328),(45660,6375),(46110,6433),(46620,6497),(47130,6568),(47640,6640),(48210,6712),(48510,6747),(48795,6793),(48810,6795),(49095,6837),(49470,6876),(49860,6929),(50130,6970),(50160,6973),(50280,6984),(50820,7043),(51435,7117),(51690,7145),(52035,7196),(52110,7201),(52410,7243),(52815,7296),(52845,7299),(53280,7353),(53430,7379),(53700,7417),(54150,7477),(54630,7537),(55155,7604),(55740,7679),(56460,7761),(56910,7816)]
def c1056tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1056 : PaidIndex 36 1056 := by
  have sub : c1056bounds ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : c1056bounds.Sublist Caps113u15.bounds)
  exact c1056tree.paid (domain := p113.wheel) (blocks := c1056bounds) (fun c h => Caps113u15.sound c (sub h)) 36 1056 (by decide +kernel)
def c1057bounds : List (ℕ × ℕ) := [(42480,5912),(43100,5986),(43770,6072),(44560,6169),(45370,6279),(46290,6392),(47280,6524),(48130,6622),(48200,6634),(48680,6702),(49310,6777),(49980,6866),(50680,6958),(51520,7056),(52420,7173),(53430,7299),(54540,7439),(54660,7456)]
def c1057tree : CapTree := (.slab .leaf .leaf)
theorem c1057 : PaidIndex 36 1057 := by
  have sub : c1057bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1057bounds.Sublist Caps113u10.bounds)
  exact c1057tree.paid (domain := p113.wheel) (blocks := c1057bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1057 (by decide +kernel)
def c1058bounds : List (ℕ × ℕ) := [(41370,5766),(41970,5836),(42600,5923),(43250,6011),(44010,6103),(44820,6208),(45770,6325),(46830,6456),(46840,6459),(47340,6529),(47570,6559),(47980,6600),(48600,6689),(49300,6775),(50030,6872),(50850,6974),(51750,7088),(52800,7215),(53900,7360),(53930,7367)]
def c1058tree : CapTree := (.slab .leaf .leaf)
theorem c1058 : PaidIndex 36 1058 := by
  have sub : c1058bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1058bounds.Sublist Caps113u10.bounds)
  exact c1058tree.paid (domain := p113.wheel) (blocks := c1058bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1058 (by decide +kernel)
def c1059bounds : List (ℕ × ℕ) := [(39720,5557),(40220,5617),(40750,5687),(41350,5763),(42060,5848),(42810,5946),(43630,6054),(44560,6169),(44930,6219),(45360,6277),(45520,6302),(45850,6338),(46320,6398),(46380,6406),(47000,6480),(47670,6566),(48410,6661),(49190,6764),(50030,6872),(50960,6990),(52000,7120),(52500,7175)]
def c1059tree : CapTree := (.slab .leaf .leaf)
theorem c1059 : PaidIndex 36 1059 := by
  have sub : c1059bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1059bounds.Sublist Caps113u10.bounds)
  exact c1059tree.paid (domain := p113.wheel) (blocks := c1059bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1059 (by decide +kernel)
def c1060bounds : List (ℕ × ℕ) := [(38160,5354),(38620,5408),(39100,5474),(39620,5541),(40200,5613),(40830,5698),(41550,5785),(42300,5888),(43110,5988),(43140,5992),(43530,6036),(43970,6094),(44100,6111),(44420,6156),(44520,6169),(44950,6220),(45450,6292),(46070,6364),(46770,6449),(47510,6549),(48370,6653),(49270,6773),(50220,6898),(50430,6925)]
def c1060tree : CapTree := (.slab .leaf .leaf)
theorem c1060 : PaidIndex 36 1060 := by
  have sub : c1060bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1060bounds.Sublist Caps113u10.bounds)
  exact c1060tree.paid (domain := p113.wheel) (blocks := c1060bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1060 (by decide +kernel)
def c1061bounds : List (ℕ × ℕ) := [(36640,5154),(36990,5199),(37350,5246),(37780,5299),(38230,5360),(38780,5424),(39340,5501),(39930,5581),(40600,5664),(41310,5759),(41350,5763),(41650,5796),(42000,5839),(42120,5860),(42300,5888),(42680,5930),(42780,5946),(43080,5982),(43560,6038),(44050,6106),(44590,6173),(45180,6250),(45820,6332),(46570,6422),(47330,6527),(48200,6634),(48440,6665)]
def c1061tree : CapTree := (.slab .leaf .leaf)
theorem c1061 : PaidIndex 36 1061 := by
  have sub : c1061bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1061bounds.Sublist Caps113u10.bounds)
  exact c1061tree.paid (domain := p113.wheel) (blocks := c1061bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1061 (by decide +kernel)
def c1062bounds : List (ℕ × ℕ) := [(35260,4971),(35580,5020),(35920,5065),(36300,5112),(36750,5166),(37240,5231),(37800,5301),(38390,5380),(39020,5465),(39710,5555),(39720,5557),(39970,5587),(40260,5622),(40510,5652),(40570,5662),(40970,5706),(41110,5729),(41350,5763),(41770,5816),(42220,5875),(42710,5938),(43230,6007),(43820,6079),(44480,6163),(45220,6256),(46030,6359),(46530,6418)]
def c1062tree : CapTree := (.slab .leaf .leaf)
theorem c1062 : PaidIndex 36 1062 := by
  have sub : c1062bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1062bounds.Sublist Caps113u10.bounds)
  exact c1062tree.paid (domain := p113.wheel) (blocks := c1062bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1062 (by decide +kernel)
def c1063bounds : List (ℕ × ℕ) := [(33870,4786),(34200,4829),(34550,4875),(34920,4926),(35300,4979),(35650,5033),(36050,5082),(36500,5140),(37010,5203),(37620,5277),(38110,5348),(38280,5363),(38310,5368),(38520,5396),(38790,5426),(38980,5458),(39010,5463),(39290,5494),(39510,5522),(39570,5534),(39870,5574),(40210,5616),(40600,5664),(41040,5717),(41530,5781),(42060,5848),(42600,5923),(43190,6001),(43840,6083),(44590,6173),(44700,6191)]
def c1063tree : CapTree := (.slab .leaf .leaf)
theorem c1063 : PaidIndex 36 1063 := by
  have sub : c1063bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1063bounds.Sublist Caps113u10.bounds)
  exact c1063tree.paid (domain := p113.wheel) (blocks := c1063bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1063 (by decide +kernel)
def c1064bounds : List (ℕ × ℕ) := [(32430,4610),(32580,4630),(32730,4651),(32950,4674),(33190,4705),(33440,4740),(33740,4773),(34100,4818),(34480,4869),(34900,4923),(35320,4983),(35770,5044),(36230,5108),(36600,5148),(36730,5164),(36800,5174),(36860,5182),(37000,5201),(37140,5220),(37290,5239),(37440,5254),(37470,5260),(37670,5287),(37890,5314),(37970,5322),(38100,5344),(38360,5374),(38650,5411),(38950,5453),(39300,5496),(39650,5545),(40050,5594),(40500,5649),(41010,5713),(41550,5785),(42140,5862),(42810,5946),(42940,5963)]
def c1064tree : CapTree := (.slab .leaf .leaf)
theorem c1064 : PaidIndex 36 1064 := by
  have sub : c1064bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1064bounds.Sublist Caps113u10.bounds)
  exact c1064tree.paid (domain := p113.wheel) (blocks := c1064bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1064 (by decide +kernel)
def c1065bounds : List (ℕ × ℕ) := [(31200,4443),(31390,4467),(31540,4493),(31680,4513),(31850,4535),(32060,4558),(32300,4589),(32550,4624),(32810,4659),(33120,4697),(33450,4742),(33880,4789),(34300,4850),(34810,4910),(35170,4960),(35280,4974),(35320,4983),(35380,4990),(35460,5004),(35560,5016),(35630,5030),(35730,5039),(35820,5054),(35830,5056),(35940,5067),(36060,5084),(36170,5101),(36310,5115),(36420,5129),(36450,5136),(36490,5140),(36680,5155),(36930,5187),(37150,5223),(37440,5254),(37770,5296),(38090,5342),(38460,5387),(38850,5437),(39290,5494),(39720,5557),(40220,5617),(40760,5689),(41240,5747)]
def c1065tree : CapTree := (.slab .leaf .leaf)
theorem c1065 : PaidIndex 36 1065 := by
  have sub : c1065bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1065bounds.Sublist Caps113u10.bounds)
  exact c1065tree.paid (domain := p113.wheel) (blocks := c1065bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1065 (by decide +kernel)
def c1066bounds : List (ℕ × ℕ) := [(29970,4286),(30110,4303),(30240,4322),(30380,4341),(30530,4362),(30730,4384),(30910,4412),(31160,4438),(31430,4474),(31680,4513),(32010,4549),(32340,4594),(32690,4643),(33090,4693),(33520,4750),(33770,4780),(33890,4791),(34010,4808),(34060,4813),(34130,4824),(34260,4842),(34370,4858),(34550,4875),(34650,4889),(34740,4901),(34920,4926),(35070,4945),(35130,4953),(35320,4983),(35530,5010),(35730,5039),(35940,5067),(36160,5099),(36420,5129),(36750,5166),(37100,5212),(37490,5263),(37920,5317),(38390,5380),(38900,5445),(39460,5519),(39620,5541)]
def c1066tree : CapTree := (.slab .leaf .leaf)
theorem c1066 : PaidIndex 36 1066 := by
  have sub : c1066bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1066bounds.Sublist Caps113u10.bounds)
  exact c1066tree.paid (domain := p113.wheel) (blocks := c1066bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1066 (by decide +kernel)
def c1067bounds : List (ℕ × ℕ) := [(28920,4152),(29190,4184),(29450,4222),(29780,4260),(30130,4309),(30510,4359),(30730,4384),(30920,4414),(30990,4419),(31260,4455),(31430,4474),(31550,4495),(31720,4520),(31860,4536),(32260,4582),(32560,4628),(32620,4639),(32740,4654),(32990,4680),(33080,4691),(33260,4715),(33580,4753),(33600,4756),(33700,4766),(33960,4800),(34350,4854),(34630,4888),(34810,4910),(34890,4920),(35160,4957),(35280,4974),(35420,4995),(35650,5033),(35760,5043),(35810,5052),(35920,5065),(36180,5102),(36510,5141),(36930,5187),(37350,5246),(37860,5307),(38050,5339)]
def c1067tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1067 : PaidIndex 36 1067 := by
  have sub : c1067bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1067bounds.Sublist Caps113u10.bounds)
  exact c1067tree.paid (domain := p113.wheel) (blocks := c1067bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1067 (by decide +kernel)
def c1068bounds : List (ℕ × ℕ) := [(27630,3980),(27660,3986),(27720,3991),(27770,3999),(27800,4005),(27850,4010),(27910,4018),(27990,4025),(28090,4038),(28230,4053),(28350,4071),(28450,4090),(28570,4105),(28680,4122),(28810,4138),(28940,4157),(29080,4175),(29280,4196),(29460,4224),(29700,4247),(29950,4284),(30230,4321),(30510,4359),(30870,4402),(31250,4454),(31360,4463),(31560,4497),(31650,4508),(31770,4525),(32050,4556),(32090,4565),(32340,4594),(32390,4604),(32610,4636),(32960,4676),(33240,4712),(33330,4725),(33420,4738),(33690,4763),(33770,4780),(33970,4802),(34260,4842),(34410,4861),(34610,4883),(34990,4934),(35370,4988),(35750,5041),(36140,5096),(36550,5144)]
def c1068tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1068 : PaidIndex 36 1068 := by
  have sub : c1068bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1068bounds.Sublist Caps113u10.bounds)
  exact c1068tree.paid (domain := p113.wheel) (blocks := c1068bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1068 (by decide +kernel)
def c1069bounds : List (ℕ × ℕ) := [(26620,3840),(26730,3852),(26830,3869),(26940,3883),(27060,3898),(27180,3917),(27270,3933),(27390,3947),(27510,3965),(27640,3982),(27780,4001),(27970,4022),(28170,4049),(28390,4077),(28600,4110),(28820,4140),(29040,4170),(29320,4204),(29680,4245),(30050,4296),(30110,4303),(30300,4331),(30450,4349),(30510,4359),(30780,4389),(30890,4407),(31110,4429),(31130,4433),(31460,4477),(31800,4527),(31900,4543),(32080,4563),(32170,4576),(32300,4589),(32520,4619),(32560,4628),(32730,4651),(33000,4681),(33020,4685),(33060,4690),(33300,4719),(33690,4763),(34100,4818),(34560,4877),(35050,4942),(35110,4949)]
def c1069tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1069 : PaidIndex 36 1069 := by
  have sub : c1069bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1069bounds.Sublist Caps113u10.bounds)
  exact c1069tree.paid (domain := p113.wheel) (blocks := c1069bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1069 (by decide +kernel)
def c1070bounds : List (ℕ × ℕ) := [(25690,3721),(25900,3747),(26110,3778),(26370,3807),(26700,3846),(27010,3895),(27220,3925),(27310,3940),(27390,3947),(27570,3970),(27650,3984),(27760,3997),(27990,4025),(28020,4032),(28180,4051),(28250,4057),(28500,4095),(28770,4131),(28830,4143),(28930,4155),(29030,4169),(29040,4170),(29190,4184),(29330,4206),(29350,4210),(29470,4226),(29700,4247),(29730,4254),(29910,4280),(29920,4281),(30130,4309),(30380,4341),(30630,4370),(30660,4376),(30750,4387),(30870,4402),(30990,4419),(31000,4421),(31170,4439),(31370,4465),(31540,4493),(31700,4518),(31750,4521),(31760,4523),(31880,4540),(32100,4567),(32350,4598),(32590,4633),(32910,4668),(33250,4713),(33690,4763),(33730,4771)]
def c1070tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1070 : PaidIndex 36 1070 := by
  have sub : c1070bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1070bounds.Sublist Caps113u10.bounds)
  exact c1070tree.paid (domain := p113.wheel) (blocks := c1070bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1070 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1047, c1047⟩,⟨1048, c1048⟩,⟨1049, c1049⟩,⟨1050, c1050⟩,⟨1051, c1051⟩,⟨1052, c1052⟩,⟨1053, c1053⟩,⟨1054, c1054⟩,⟨1055, c1055⟩,⟨1056, c1056⟩,⟨1057, c1057⟩,⟨1058, c1058⟩,⟨1059, c1059⟩,⟨1060, c1060⟩,⟨1061, c1061⟩,⟨1062, c1062⟩,⟨1063, c1063⟩,⟨1064, c1064⟩,⟨1065, c1065⟩,⟨1066, c1066⟩,⟨1067, c1067⟩,⟨1068, c1068⟩,⟨1069, c1069⟩,⟨1070, c1070⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1071bounds : List (ℕ × ℕ) := [(25020,3632),(25200,3657),(25390,3684),(25620,3712),(25890,3743),(26160,3785),(26500,3824),(26570,3831),(26760,3859),(26860,3873),(26970,3888),(27080,3903),(27180,3917),(27390,3947),(27630,3980),(27900,4015),(28140,4043),(28230,4053),(28290,4063),(28430,4086),(28540,4102),(28580,4106),(28750,4128),(28920,4152),(29090,4176),(29310,4201),(29530,4232),(29800,4265),(29820,4266),(29930,4281),(30050,4296),(30110,4303),(30170,4312),(30300,4331),(30450,4349),(30520,4362),(30630,4370),(30840,4397),(31090,4427),(31360,4463),(31590,4502),(31850,4535),(32160,4573),(32400,4606)]
def c1071tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1071 : PaidIndex 36 1071 := by
  have sub : c1071bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1071bounds.Sublist Caps113u10.bounds)
  exact c1071tree.paid (domain := p113.wheel) (blocks := c1071bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1071 (by decide +kernel)
def c1072bounds : List (ℕ × ℕ) := [(24610,3572),(24680,3583),(24750,3594),(24860,3604),(24920,3620),(24970,3629),(25040,3636),(25130,3646),(25230,3660),(25310,3674),(25420,3686),(25550,3700),(25690,3721),(25880,3741),(26050,3768),(26280,3793),(26530,3826),(26810,3864),(27090,3903),(27340,3945),(27640,3982),(27770,3999),(27930,4020),(27990,4025),(28000,4028),(28140,4043),(28360,4074),(28570,4105),(28790,4136),(29020,4167),(29310,4201),(29410,4218),(29530,4232),(29620,4243),(29700,4247),(29720,4252),(29850,4272),(30040,4295),(30240,4322),(30460,4351),(30720,4382),(30990,4419),(31290,4459),(31540,4493)]
def c1072tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1072 : PaidIndex 36 1072 := by
  have sub : c1072bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1072bounds.Sublist Caps113u10.bounds)
  exact c1072tree.paid (domain := p113.wheel) (blocks := c1072bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1072 (by decide +kernel)
def c1073bounds : List (ℕ × ℕ) := [(23730,3458),(23890,3481),(24090,3503),(24290,3533),(24530,3562),(24800,3599),(25050,3638),(25130,3646),(25240,3663),(25310,3674),(25350,3679),(25500,3696),(25620,3712),(25680,3718),(25890,3743),(25950,3757),(26040,3768),(26080,3774),(26340,3803),(26620,3840),(26700,3846),(26830,3869),(26930,3882),(26970,3888),(27110,3908),(27230,3927),(27240,3929),(27390,3947),(27570,3970),(27630,3980),(27750,3996),(27970,4022),(28230,4053),(28250,4057),(28340,4070),(28420,4083),(28450,4090),(28480,4094),(28560,4103),(28630,4113),(28690,4123),(28770,4131),(28830,4143),(28920,4152),(28950,4158),(29010,4164),(29120,4179),(29260,4194),(29280,4196),(29320,4204),(29380,4214),(29530,4232),(29730,4254),(29940,4282),(30170,4312),(30420,4346),(30720,4382),(31050,4425),(31120,4431)]
def c1073tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1073 : PaidIndex 36 1073 := by
  have sub : c1073bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps113u10.bounds)
  exact c1073tree.paid (domain := p113.wheel) (blocks := c1073bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(22840,3338),(23040,3361),(23270,3391),(23540,3426),(23770,3465),(24030,3499),(24220,3519),(24340,3538),(24390,3541),(24570,3568),(24680,3583),(24750,3594),(24920,3620),(25020,3632),(25030,3634),(25130,3646),(25330,3677),(25570,3705),(25590,3709),(25690,3721),(25810,3736),(25880,3741),(25930,3754),(26070,3771),(26180,3787),(26250,3792),(26460,3817),(26550,3828),(26700,3846),(26940,3883),(27140,3913),(27180,3917),(27210,3923),(27270,3933),(27330,3942),(27410,3951),(27420,3953),(27490,3963),(27600,3974),(27670,3988),(27690,3990),(27790,4003),(27910,4018),(27980,4024),(28030,4035),(28170,4049),(28180,4051),(28360,4074),(28530,4099),(28690,4123),(28890,4148),(29090,4176),(29320,4204),(29560,4239),(29850,4272),(29890,4280)]
def c1074tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1074 : PaidIndex 36 1074 := by
  have sub : c1074bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps113u10.bounds)
  exact c1074tree.paid (domain := p113.wheel) (blocks := c1074bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(21960,3218),(22120,3241),(22290,3264),(22450,3290),(22680,3313),(22900,3348),(23150,3380),(23270,3391),(23420,3413),(23440,3417),(23590,3434),(23730,3458),(23750,3461),(23920,3485),(24060,3502),(24150,3510),(24390,3541),(24630,3575),(24660,3578),(24730,3591),(24870,3606),(24910,3618),(24960,3627),(25060,3640),(25180,3655),(25290,3672),(25430,3688),(25480,3694),(25520,3698),(25590,3709),(25770,3731),(25950,3757),(26060,3770),(26110,3778),(26160,3785),(26250,3792),(26360,3805),(26440,3814),(26470,3820),(26610,3837),(26740,3855),(26750,3857),(26880,3876),(27040,3897),(27060,3898),(27070,3901),(27200,3920),(27330,3942),(27480,3960),(27650,3984),(27840,4008),(28080,4036),(28350,4071),(28600,4110),(28710,4126)]
def c1075tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1075 : PaidIndex 36 1075 := by
  have sub : c1075bounds ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps113u10.bounds)
  exact c1075tree.paid (domain := p113.wheel) (blocks := c1075bounds) (fun c h => Caps113u10.sound c (sub h)) 36 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(21180,3046),(21396,3078),(21640,3110),(21908,3145),(22208,3184),(22516,3228),(22840,3273),(23232,3319),(23696,3377),(24220,3444),(24772,3519),(25344,3600),(25964,3684),(26688,3774),(27480,3878),(27580,3890)]
def c1076tree : CapTree := .leaf
theorem c1076 : PaidIndex 36 1076 := by
  have sub : c1076bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps113u4.bounds)
  exact c1076tree.paid (domain := p113.wheel) (blocks := c1076bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(20280,2933),(20400,2951),(20548,2968),(20744,2990),(20944,3019),(21184,3048),(21440,3083),(21724,3120),(22004,3161),(22332,3202),(22684,3250),(23068,3301),(23536,3357),(24048,3425),(24632,3499),(25232,3584),(25884,3672),(26492,3750)]
def c1077tree : CapTree := .leaf
theorem c1077 : PaidIndex 36 1077 := by
  have sub : c1077bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps113u4.bounds)
  exact c1077tree.paid (domain := p113.wheel) (blocks := c1077bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(19472,2826),(19584,2840),(19708,2856),(19868,2874),(20044,2898),(20208,2923),(20372,2947),(20568,2971),(20808,3000),(21072,3035),(21364,3073),(21696,3116),(22020,3163),(22420,3212),(22824,3270),(23280,3329),(23820,3395),(24448,3474),(25108,3566),(25448,3614)]
def c1078tree : CapTree := .leaf
theorem c1078 : PaidIndex 36 1078 := by
  have sub : c1078bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps113u4.bounds)
  exact c1078tree.paid (domain := p113.wheel) (blocks := c1078bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(19256,2790),(19372,2808),(19468,2825),(19576,2839),(19700,2855),(19856,2873),(20040,2896),(20208,2923),(20372,2947),(20568,2971),(20808,3000),(21072,3035),(21364,3073),(21696,3116),(22020,3163),(22420,3212),(22824,3270),(23280,3329),(23820,3395),(24444,3472)]
def c1079tree : CapTree := .leaf
theorem c1079 : PaidIndex 36 1079 := by
  have sub : c1079bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps113u4.bounds)
  exact c1079tree.paid (domain := p113.wheel) (blocks := c1079bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1079 (by decide +kernel)
def c1080bounds : List (ℕ × ℕ) := [(18700,2717),(18800,2727),(18868,2742),(18932,2752),(18988,2761),(19068,2769),(19192,2781),(19308,2799),(19424,2816),(19528,2833),(19644,2848),(19800,2865),(19940,2888),(20104,2908),(20272,2932),(20448,2957),(20652,2982),(20888,3012),(21180,3046),(21480,3089),(21816,3133),(22180,3182),(22548,3235),(22972,3289),(23492,3351),(24052,3426),(24120,3433)]
def c1080tree : CapTree := .leaf
theorem c1080 : PaidIndex 36 1080 := by
  have sub : c1080bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps113u4.bounds)
  exact c1080tree.paid (domain := p113.wheel) (blocks := c1080bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(17984,2620),(18064,2630),(18156,2642),(18240,2655),(18336,2668),(18452,2682),(18572,2699),(18688,2716),(18828,2733),(18944,2754),(19120,2771),(19284,2797),(19452,2820),(19628,2845),(19844,2871),(20076,2901),(20300,2936),(20552,2969),(20840,3006),(21184,3048),(21520,3098),(21924,3148),(22392,3207),(22860,3274),(23424,3344),(23480,3349)]
def c1081tree : CapTree := .leaf
theorem c1081 : PaidIndex 36 1081 := by
  have sub : c1081bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps113u4.bounds)
  exact c1081tree.paid (domain := p113.wheel) (blocks := c1081bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(17260,2523),(17296,2528),(17320,2533),(17364,2537),(17404,2543),(17444,2549),(17496,2555),(17532,2562),(17588,2568),(17648,2576),(17700,2584),(17736,2591),(17776,2597),(17836,2603),(17912,2612),(18000,2622),(18108,2636),(18216,2652),(18336,2668),(18484,2685),(18632,2707),(18808,2729),(18944,2754),(19160,2774),(19356,2806),(19540,2835),(19748,2862),(19956,2891),(20208,2923),(20484,2960),(20808,3000),(21180,3046),(21560,3102),(21992,3158),(22476,3221),(22556,3237)]
def c1082tree : CapTree := .leaf
theorem c1082 : PaidIndex 36 1082 := by
  have sub : c1082bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps113u4.bounds)
  exact c1082tree.paid (domain := p113.wheel) (blocks := c1082bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(16784,2461),(17016,2494),(17304,2529),(17632,2572),(17984,2620),(18380,2673),(18788,2726),(18824,2732),(18984,2759),(19224,2786),(19296,2798),(19320,2800),(19460,2823),(19712,2857),(20024,2894),(20316,2940),(20656,2983),(21064,3032),(21492,3093),(21664,3113)]
def c1083tree : CapTree := (.slab .leaf .leaf)
theorem c1083 : PaidIndex 36 1083 := by
  have sub : c1083bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps113u4.bounds)
  exact c1083tree.paid (domain := p113.wheel) (blocks := c1083bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(16132,2372),(16356,2403),(16604,2437),(16872,2473),(17192,2513),(17528,2561),(17908,2611),(18028,2626),(18220,2653),(18336,2668),(18452,2682),(18564,2697),(18688,2716),(18928,2751),(19224,2786),(19488,2829),(19816,2868),(20172,2917),(20552,2969),(20812,3001)]
def c1084tree : CapTree := (.slab .leaf .leaf)
theorem c1084 : PaidIndex 36 1084 := by
  have sub : c1084bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps113u4.bounds)
  exact c1084tree.paid (domain := p113.wheel) (blocks := c1084bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(15468,2285),(15676,2309),(15880,2340),(16104,2370),(16356,2403),(16620,2440),(16912,2480),(17264,2524),(17296,2528),(17448,2550),(17640,2573),(17652,2577),(17820,2601),(17844,2605),(18032,2628),(18272,2659),(18540,2694),(18840,2734),(19184,2778),(19488,2829),(19868,2874),(19988,2893)]
def c1085tree : CapTree := (.slab .leaf .leaf)
theorem c1085 : PaidIndex 36 1085 := by
  have sub : c1085bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps113u4.bounds)
  exact c1085tree.paid (domain := p113.wheel) (blocks := c1085bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1085 (by decide +kernel)
def c1086bounds : List (ℕ × ℕ) := [(14880,2206),(15040,2229),(15236,2253),(15460,2283),(15720,2316),(15988,2355),(16304,2396),(16616,2439),(16632,2442),(16776,2460),(16940,2483),(17008,2492),(17136,2508),(17148,2510),(17364,2537),(17620,2571),(17896,2608),(18188,2649),(18536,2693),(18884,2744),(19200,2782)]
def c1086tree : CapTree := (.slab .leaf .leaf)
theorem c1086 : PaidIndex 36 1086 := by
  have sub : c1086bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps113u4.bounds)
  exact c1086tree.paid (domain := p113.wheel) (blocks := c1086bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(14308,2122),(14448,2145),(14584,2166),(14748,2187),(14916,2211),(15092,2236),(15316,2263),(15564,2296),(15840,2334),(15920,2346),(16028,2358),(16144,2374),(16148,2375),(16252,2391),(16392,2407),(16480,2421),(16544,2428),(16696,2451),(16872,2473),(17068,2499),(17296,2528),(17532,2562),(17776,2597),(18096,2633),(18444,2680)]
def c1087tree : CapTree := (.slab .leaf .leaf)
theorem c1087 : PaidIndex 36 1087 := by
  have sub : c1087bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps113u4.bounds)
  exact c1087tree.paid (domain := p113.wheel) (blocks := c1087bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(13736,2046),(13876,2065),(14024,2086),(14196,2108),(14376,2133),(14552,2161),(14748,2187),(14944,2217),(15192,2246),(15280,2260),(15344,2269),(15444,2279),(15464,2284),(15556,2294),(15680,2310),(15780,2325),(15796,2329),(15836,2334),(15920,2346),(16052,2364),(16204,2384),(16392,2407),(16596,2435),(16820,2465),(17044,2498),(17316,2531),(17632,2572),(17716,2588)]
def c1088tree : CapTree := (.slab .leaf .leaf)
theorem c1088 : PaidIndex 36 1088 := by
  have sub : c1088bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps113u4.bounds)
  exact c1088tree.paid (domain := p113.wheel) (blocks := c1088bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(13180,1972),(13320,1987),(13472,2008),(13640,2031),(13816,2056),(14004,2083),(14220,2111),(14440,2143),(14684,2177),(14688,2178),(14772,2188),(14848,2199),(14916,2211),(14924,2213),(14992,2221),(15060,2232),(15156,2243),(15208,2250),(15220,2253),(15264,2256),(15396,2273),(15552,2293),(15720,2316),(15884,2341),(16060,2366),(16260,2392),(16500,2422),(16764,2457),(17020,2495)]
def c1089tree : CapTree := (.slab .leaf .leaf)
theorem c1089 : PaidIndex 36 1089 := by
  have sub : c1089bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps113u4.bounds)
  exact c1089tree.paid (domain := p113.wheel) (blocks := c1089bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(12668,1899),(12760,1912),(12860,1926),(12960,1941),(13080,1955),(13192,1974),(13344,1991),(13500,2014),(13684,2038),(13876,2065),(14080,2094),(14100,2096),(14168,2103),(14228,2113),(14308,2122),(14324,2125),(14376,2133),(14440,2143),(14496,2153),(14564,2162),(14628,2171),(14644,2172),(14732,2184),(14836,2197),(14916,2211),(15004,2224),(15108,2238),(15236,2253),(15384,2272),(15556,2294),(15740,2320),(15924,2347),(16148,2375),(16348,2401)]
def c1090tree : CapTree := (.slab .leaf .leaf)
theorem c1090 : PaidIndex 36 1090 := by
  have sub : c1090bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps113u4.bounds)
  exact c1090tree.paid (domain := p113.wheel) (blocks := c1090bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1090 (by decide +kernel)
def c1091bounds : List (ℕ × ℕ) := [(12208,1833),(12324,1850),(12436,1867),(12544,1884),(12676,1901),(12824,1921),(12980,1943),(13160,1967),(13356,1994),(13580,2022),(13584,2023),(13652,2033),(13712,2044),(13788,2053),(13824,2058),(13872,2064),(13968,2077),(14056,2091),(14068,2091),(14184,2106),(14312,2123),(14432,2142),(14544,2160),(14684,2177),(14840,2198),(14992,2221),(15168,2244),(15380,2271),(15592,2302),(15704,2314)]
def c1091tree : CapTree := (.slab .leaf .leaf)
theorem c1091 : PaidIndex 36 1091 := by
  have sub : c1091bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps113u4.bounds)
  exact c1091tree.paid (domain := p113.wheel) (blocks := c1091bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(11700,1766),(11744,1776),(11812,1783),(11912,1793),(12020,1808),(12120,1824),(12256,1840),(12368,1860),(12500,1877),(12660,1897),(12828,1922),(13020,1947),(13064,1953),(13096,1959),(13144,1964),(13176,1971),(13200,1975),(13240,1980),(13312,1986),(13368,1997),(13424,2004),(13440,2005),(13508,2015),(13516,2016),(13604,2027),(13684,2038),(13780,2052),(13896,2067),(14016,2084),(14152,2102),(14312,2123),(14460,2146),(14604,2169),(14784,2190),(14944,2217),(15084,2236)]
def c1092tree : CapTree := (.slab .leaf .leaf)
theorem c1092 : PaidIndex 36 1092 := by
  have sub : c1092bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps113u4.bounds)
  exact c1092tree.paid (domain := p113.wheel) (blocks := c1092bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(11392,1724),(11456,1734),(11528,1743),(11604,1754),(11700,1766),(11772,1781),(11900,1791),(12048,1810),(12208,1833),(12360,1858),(12516,1880),(12676,1901),(12700,1905),(12708,1906),(12752,1911),(12808,1917),(12860,1926),(12924,1933),(12936,1934),(12984,1944),(13004,1945),(13080,1955),(13160,1967),(13236,1979),(13332,1990),(13440,2005),(13560,2021),(13684,2038),(13824,2058),(13980,2079),(14152,2102),(14340,2128),(14488,2152)]
def c1093tree : CapTree := (.slab .leaf .leaf)
theorem c1093 : PaidIndex 36 1093 := by
  have sub : c1093bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps113u4.bounds)
  exact c1093tree.paid (domain := p113.wheel) (blocks := c1093bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(11244,1704),(11308,1714),(11380,1723),(11456,1734),(11556,1746),(11648,1761),(11740,1775),(11860,1789),(12000,1806),(12188,1829),(12356,1857),(12504,1878),(12528,1883),(12564,1886),(12612,1892),(12644,1897),(12668,1899),(12740,1907),(12812,1918),(12900,1929),(12964,1942),(13044,1952),(13144,1964),(13236,1979),(13352,1993),(13480,2010),(13624,2030),(13768,2051),(13948,2073),(14104,2097)]
def c1094tree : CapTree := (.slab .leaf .leaf)
theorem c1094 : PaidIndex 36 1094 := by
  have sub : c1094bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps113u4.bounds)
  exact c1094tree.paid (domain := p113.wheel) (blocks := c1094bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1094 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1071, c1071⟩,⟨1072, c1072⟩,⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩,⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩,⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩,⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1095bounds : List (ℕ × ℕ) := [(10836,1645),(10904,1657),(10996,1668),(11088,1682),(11188,1696),(11296,1711),(11424,1728),(11564,1747),(11716,1769),(11908,1792),(12052,1812),(12104,1821),(12188,1829),(12268,1842),(12324,1850),(12340,1854),(12420,1865),(12476,1873),(12500,1877),(12600,1889),(12696,1904),(12816,1919),(12948,1937),(13088,1957),(13232,1978),(13384,2000),(13584,2023),(13788,2053),(13916,2070)]
def c1095tree : CapTree := (.slab .leaf .leaf)
theorem c1095 : PaidIndex 36 1095 := by
  have sub : c1095bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps113u4.bounds)
  exact c1095tree.paid (domain := p113.wheel) (blocks := c1095bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(10424,1586),(10516,1599),(10624,1613),(10724,1630),(10836,1645),(10960,1662),(11084,1681),(11208,1700),(11360,1719),(11528,1743),(11556,1746),(11580,1750),(11608,1755),(11640,1759),(11688,1764),(11708,1768),(11724,1771),(11760,1777),(11792,1782),(11844,1787),(11924,1795),(11928,1796),(11992,1805),(12000,1806),(12088,1819),(12200,1832),(12304,1849),(12420,1865),(12520,1882),(12660,1897),(12816,1919),(12964,1942),(13148,1965),(13352,1993),(13368,1997)]
def c1096tree : CapTree := (.slab .leaf .leaf)
theorem c1096 : PaidIndex 36 1096 := by
  have sub : c1096bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps113u4.bounds)
  exact c1096tree.paid (domain := p113.wheel) (blocks := c1096bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1096 (by decide +kernel)
def c1097bounds : List (ℕ × ℕ) := [(9984,1528),(10052,1535),(10108,1546),(10176,1554),(10272,1565),(10372,1579),(10476,1595),(10612,1611),(10740,1632),(10860,1651),(11008,1670),(11140,1692),(11160,1693),(11240,1703),(11340,1716),(11356,1718),(11464,1736),(11524,1742),(11584,1752),(11724,1771),(11740,1775),(11820,1784),(11908,1792),(11928,1796),(12052,1812),(12096,1820),(12164,1828),(12196,1831),(12336,1853),(12484,1874),(12660,1897),(12840,1923)]
def c1097tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1097 : PaidIndex 36 1097 := by
  have sub : c1097bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps113u4.bounds)
  exact c1097tree.paid (domain := p113.wheel) (blocks := c1097bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(9604,1473),(9688,1481),(9768,1494),(9852,1506),(9952,1519),(10020,1534),(10104,1545),(10216,1558),(10352,1575),(10480,1596),(10644,1616),(10680,1621),(10716,1627),(10740,1632),(10768,1636),(10800,1640),(10804,1641),(10836,1645),(10860,1651),(10892,1654),(10928,1659),(10972,1665),(10980,1666),(11032,1671),(11076,1680),(11116,1687),(11160,1693),(11208,1700),(11264,1707),(11340,1716),(11416,1727),(11504,1739),(11584,1752),(11688,1764),(11768,1780),(11912,1793),(12068,1815),(12248,1838),(12336,1853)]
def c1098tree : CapTree := (.slab .leaf .leaf)
theorem c1098 : PaidIndex 36 1098 := by
  have sub : c1098bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps113u4.bounds)
  exact c1098tree.paid (domain := p113.wheel) (blocks := c1098bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(9244,1423),(9300,1432),(9352,1440),(9424,1449),(9508,1460),(9604,1473),(9732,1488),(9868,1507),(9984,1528),(10108,1546),(10272,1565),(10276,1566),(10328,1572),(10380,1581),(10440,1589),(10456,1592),(10508,1598),(10584,1607),(10644,1616),(10672,1619),(10748,1633),(10836,1645),(10912,1658),(11008,1670),(11104,1685),(11204,1699),(11328,1715),(11456,1734),(11600,1753),(11740,1775),(11848,1788)]
def c1099tree : CapTree := (.slab .leaf .leaf)
theorem c1099 : PaidIndex 36 1099 := by
  have sub : c1099bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps113u4.bounds)
  exact c1099tree.paid (domain := p113.wheel) (blocks := c1099bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(8868,1370),(8908,1375),(8948,1381),(8980,1388),(9000,1392),(9036,1396),(9076,1401),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9816,1502),(9852,1506),(9888,1509),(9932,1515),(9960,1521),(9972,1525),(9984,1528),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10100,1544),(10104,1545),(10112,1547),(10132,1549),(10152,1551),(10176,1554),(10220,1559),(10228,1560),(10276,1566),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11380,1723)]
def c1100tree : CapTree := (.slab .leaf .leaf)
theorem c1100 : PaidIndex 36 1100 := by
  have sub : c1100bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps113u4.bounds)
  exact c1100tree.paid (domain := p113.wheel) (blocks := c1100bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(8752,1352),(8796,1357),(8832,1364),(8868,1370),(8908,1375),(8948,1381),(8980,1388),(9000,1392),(9036,1396),(9076,1401),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9716,1486),(9736,1489),(9756,1492),(9768,1494),(9784,1497),(9796,1499),(9812,1501),(9816,1502),(9820,1503),(9828,1504),(9848,1505),(9888,1509),(9932,1515),(9960,1521),(9972,1525),(9984,1528),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10932,1660)]
def c1101tree : CapTree := (.slab .leaf .leaf)
theorem c1101 : PaidIndex 36 1101 := by
  have sub : c1101bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps113u4.bounds)
  exact c1101tree.paid (domain := p113.wheel) (blocks := c1101bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(8544,1324),(8620,1332),(8704,1344),(8796,1357),(8872,1371),(8960,1383),(9060,1397),(9156,1412),(9264,1427),(9384,1444),(9456,1454),(9480,1456),(9508,1460),(9528,1463),(9532,1464),(9568,1468),(9604,1473),(9664,1479),(9700,1483),(9732,1488),(9796,1499),(9888,1509),(9964,1523),(10020,1534),(10092,1543),(10176,1554),(10284,1567),(10416,1584),(10568,1604),(10716,1627),(10788,1640)]
def c1102tree : CapTree := (.slab .leaf .leaf)
theorem c1102 : PaidIndex 36 1102 := by
  have sub : c1102bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps113u4.bounds)
  exact c1102tree.paid (domain := p113.wheel) (blocks := c1102bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(8208,1277),(8248,1283),(8304,1290),(8372,1298),(8448,1309),(8532,1321),(8628,1334),(8732,1349),(8832,1364),(8948,1381),(9064,1399),(9144,1411),(9204,1417),(9240,1421),(9328,1436),(9340,1439),(9432,1450),(9448,1453),(9552,1466),(9644,1478),(9704,1484),(9744,1490),(9848,1505),(9880,1508),(9960,1521),(10068,1539),(10176,1554),(10328,1572),(10476,1595),(10500,1597)]
def c1103tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1103 : PaidIndex 36 1103 := by
  have sub : c1103bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps113u4.bounds)
  exact c1103tree.paid (domain := p113.wheel) (blocks := c1103bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1103 (by decide +kernel)
def c1104bounds : List (ℕ × ℕ) := [(7908,1231),(7960,1239),(8020,1247),(8076,1257),(8132,1266),(8192,1274),(8256,1284),(8332,1294),(8412,1306),(8512,1318),(8628,1334),(8752,1352),(8804,1359),(8872,1371),(8896,1372),(8952,1382),(9004,1394),(9080,1402),(9088,1403),(9196,1416),(9244,1423),(9288,1430),(9300,1432),(9336,1438),(9408,1446),(9424,1449),(9484,1457),(9568,1468),(9580,1469),(9700,1483),(9816,1502),(9952,1519),(10080,1540),(10088,1543)]
def c1104tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1104 : PaidIndex 36 1104 := by
  have sub : c1104bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps113u4.bounds)
  exact c1104tree.paid (domain := p113.wheel) (blocks := c1104bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(7596,1185),(7636,1192),(7672,1198),(7712,1204),(7772,1210),(7836,1220),(7896,1229),(7960,1239),(8024,1249),(8080,1259),(8144,1268),(8220,1278),(8304,1290),(8400,1302),(8444,1308),(8500,1317),(8512,1318),(8572,1326),(8656,1336),(8664,1337),(8724,1347),(8748,1351),(8832,1364),(8864,1369),(8904,1374),(8916,1377),(8948,1381),(8976,1387),(8992,1391),(9000,1392),(9032,1395),(9072,1400),(9088,1403),(9124,1407),(9168,1415),(9196,1416),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9692,1482)]
def c1105tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1105 : PaidIndex 36 1105 := by
  have sub : c1105bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps113u4.bounds)
  exact c1105tree.paid (domain := p113.wheel) (blocks := c1105bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(7320,1151),(7392,1161),(7492,1172),(7608,1188),(7716,1205),(7720,1206),(7800,1215),(7860,1224),(7896,1229),(7960,1239),(7992,1244),(8080,1259),(8104,1262),(8172,1270),(8188,1273),(8232,1280),(8304,1290),(8384,1300),(8392,1301),(8492,1315),(8532,1321),(8608,1329),(8612,1330),(8684,1340),(8732,1349),(8752,1352),(8828,1363),(8836,1366),(8908,1375),(8976,1387),(9060,1397),(9144,1411),(9248,1424),(9308,1433)]
def c1106tree : CapTree := (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
theorem c1106 : PaidIndex 36 1106 := by
  have sub : c1106bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps113u4.bounds)
  exact c1106tree.paid (domain := p113.wheel) (blocks := c1106bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(7004,1104),(7024,1107),(7056,1111),(7084,1116),(7108,1120),(7132,1124),(7156,1128),(7188,1131),(7228,1137),(7264,1143),(7308,1149),(7340,1156),(7392,1161),(7468,1169),(7572,1181),(7668,1197),(7772,1210),(7776,1211),(7788,1214),(7804,1217),(7832,1219),(7860,1224),(7888,1228),(7896,1229),(7920,1232),(7948,1237),(7984,1242),(8020,1247),(8024,1249),(8048,1253),(8060,1255),(8076,1257),(8104,1262),(8132,1266),(8172,1270),(8208,1277),(8240,1282),(8272,1287),(8324,1292),(8384,1300),(8452,1310),(8528,1320),(8620,1332),(8724,1347),(8828,1363),(8932,1379),(8940,1380)]
def c1107tree : CapTree := (.slab .leaf .leaf)
theorem c1107 : PaidIndex 36 1107 := by
  have sub : c1107bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps113u4.bounds)
  exact c1107tree.paid (domain := p113.wheel) (blocks := c1107bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(6748,1066),(6788,1072),(6844,1079),(6888,1087),(6936,1093),(6988,1102),(7044,1110),(7104,1119),(7168,1129),(7236,1139),(7312,1150),(7392,1161),(7464,1168),(7492,1172),(7504,1175),(7512,1176),(7528,1179),(7576,1182),(7620,1189),(7636,1192),(7660,1196),(7704,1202),(7744,1209),(7760,1209),(7828,1218),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8588,1327)]
def c1108tree : CapTree := (.slab .leaf .leaf)
theorem c1108 : PaidIndex 36 1108 := by
  have sub : c1108bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps113u4.bounds)
  exact c1108tree.paid (domain := p113.wheel) (blocks := c1108bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(6472,1025),(6484,1028),(6512,1030),(6540,1034),(6560,1039),(6576,1042),(6588,1045),(6612,1047),(6640,1051),(6668,1055),(6692,1059),(6736,1063),(6780,1070),(6820,1077),(6876,1084),(6936,1093),(6988,1102),(7044,1110),(7104,1119),(7168,1129),(7192,1132),(7208,1136),(7232,1138),(7236,1139),(7260,1142),(7288,1147),(7312,1150),(7320,1151),(7340,1156),(7360,1159),(7392,1161),(7444,1167),(7460,1167),(7516,1177),(7576,1182),(7604,1187),(7620,1189),(7660,1196),(7700,1201),(7704,1202),(7760,1209),(7800,1215),(7828,1218),(7836,1220),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8184,1272),(8248,1283)]
def c1109tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1109 : PaidIndex 36 1109 := by
  have sub : c1109bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps113u4.bounds)
  exact c1109tree.paid (domain := p113.wheel) (blocks := c1109bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1109 (by decide +kernel)
def c1110bounds : List (ℕ × ℕ) := [(6224,990),(6256,993),(6280,998),(6300,1001),(6328,1005),(6368,1010),(6412,1016),(6452,1023),(6512,1030),(6560,1039),(6612,1047),(6668,1055),(6740,1064),(6812,1076),(6888,1087),(6908,1090),(6948,1096),(6976,1099),(6988,1102),(7036,1109),(7072,1113),(7084,1116),(7132,1124),(7152,1127),(7188,1131),(7240,1140),(7260,1142),(7268,1145),(7284,1146),(7308,1149),(7320,1151),(7332,1154),(7340,1156),(7348,1157),(7360,1159),(7392,1161),(7428,1166),(7464,1168),(7488,1171),(7528,1179),(7572,1181),(7652,1194),(7728,1207),(7832,1219),(7924,1234)]
def c1110tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1110 : PaidIndex 36 1110 := by
  have sub : c1110bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps113u4.bounds)
  exact c1110tree.paid (domain := p113.wheel) (blocks := c1110bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(6008,957),(6044,964),(6092,969),(6136,977),(6180,983),(6232,991),(6292,1000),(6360,1009),(6432,1020),(6516,1031),(6588,1045),(6648,1053),(6680,1057),(6696,1060),(6760,1068),(6788,1072),(6832,1078),(6872,1083),(6904,1089),(6984,1101),(7024,1107),(7072,1113),(7076,1114),(7112,1121),(7152,1127),(7156,1128),(7200,1133),(7232,1138),(7256,1141),(7312,1150),(7360,1159),(7460,1167),(7576,1182),(7612,1189)]
def c1111tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1111 : PaidIndex 36 1111 := by
  have sub : c1111bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps113u4.bounds)
  exact c1111tree.paid (domain := p113.wheel) (blocks := c1111bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(5764,922),(5804,926),(5836,933),(5880,938),(5940,945),(5996,954),(6044,964),(6096,970),(6148,980),(6216,988),(6284,999),(6368,1010),(6400,1014),(6448,1022),(6452,1023),(6512,1030),(6556,1037),(6564,1040),(6608,1047),(6624,1048),(6688,1058),(6696,1060),(6736,1063),(6760,1068),(6772,1069),(6808,1075),(6852,1080),(6856,1081),(6904,1089),(6936,1093),(6948,1096),(6952,1097),(6996,1103),(7056,1111),(7108,1120),(7168,1129),(7232,1138),(7300,1148),(7312,1150)]
def c1112tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1112 : PaidIndex 36 1112 := by
  have sub : c1112bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps113u4.bounds)
  exact c1112tree.paid (domain := p113.wheel) (blocks := c1112bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(5532,889),(5548,892),(5588,895),(5616,901),(5656,906),(5720,912),(5772,923),(5824,930),(5880,938),(5956,948),(6024,960),(6100,972),(6140,978),(6180,983),(6232,991),(6276,997),(6284,999),(6348,1007),(6420,1018),(6448,1022),(6484,1028),(6500,1029),(6520,1033),(6560,1039),(6576,1042),(6588,1045),(6636,1050),(6652,1054),(6676,1056),(6688,1058),(6748,1066),(6808,1075),(6876,1084),(6948,1096),(7024,1107)]
def c1113tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1113 : PaidIndex 36 1113 := by
  have sub : c1113bounds ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps113u4.bounds)
  exact c1113tree.paid (domain := p113.wheel) (blocks := c1113bounds) (fun c h => Caps113u4.sound c (sub h)) 36 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(5366,859),(5450,869),(5570,883),(5698,902),(5820,923),(5948,938),(5970,943),(6026,952),(6100,963),(6114,964),(6230,978),(6354,997),(6480,1017),(6620,1037),(6745,1055)]
def c1114tree : CapTree := (.slab .leaf .leaf)
theorem c1114 : PaidIndex 36 1114 := by
  have sub : c1114bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps113u1.bounds)
  exact c1114tree.paid (domain := p113.wheel) (blocks := c1114bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1114 (by decide +kernel)
def c1115bounds : List (ℕ × ℕ) := [(5250,839),(5324,852),(5420,864),(5546,880),(5686,900),(5768,916),(5820,923),(5856,925),(5862,926),(5952,939),(6054,955),(6182,971),(6316,992),(6470,1013),(6479,1017)]
def c1115tree : CapTree := (.slab .leaf .leaf)
theorem c1115 : PaidIndex 36 1115 := by
  have sub : c1115bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps113u1.bounds)
  exact c1115tree.paid (domain := p113.wheel) (blocks := c1115bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(5180,829),(5266,842),(5352,856),(5462,870),(5612,888),(5709,903),(5720,905),(5800,919),(5888,932),(5978,946),(6096,961),(6250,980),(6308,990)]
def c1116tree : CapTree := (.slab .leaf .leaf)
theorem c1116 : PaidIndex 36 1116 := by
  have sub : c1116bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps113u1.bounds)
  exact c1116tree.paid (domain := p113.wheel) (blocks := c1116bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(4960,799),(5032,809),(5118,820),(5196,834),(5292,847),(5402,863),(5468,872),(5556,881),(5634,892),(5652,895),(5748,911),(5862,926),(5976,944),(6102,963),(6224,977)]
def c1117tree : CapTree := (.slab .leaf .leaf)
theorem c1117 : PaidIndex 36 1117 := by
  have sub : c1117bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps113u1.bounds)
  exact c1117tree.paid (domain := p113.wheel) (blocks := c1117bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(4754,769),(4802,776),(4866,784),(4944,794),(5012,807),(5102,818),(5192,833),(5250,839),(5292,847),(5328,853),(5366,859),(5414,864),(5424,865),(5496,875),(5598,886),(5710,903),(5808,921),(5944,937),(5979,947)]
def c1118tree : CapTree := (.slab .leaf .leaf)
theorem c1118 : PaidIndex 36 1118 := by
  have sub : c1118bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps113u1.bounds)
  exact c1118tree.paid (domain := p113.wheel) (blocks := c1118bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1118 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1095, c1095⟩,⟨1096, c1096⟩,⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩,⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩,⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩,⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1119bounds : List (ℕ × ℕ) := [(4606,742),(4656,754),(4720,763),(4790,773),(4878,785),(4960,799),(5032,809),(5066,813),(5068,814),(5118,820),(5176,828),(5184,830),(5203,835),(5238,838),(5296,848),(5364,857),(5446,868),(5556,881),(5682,899),(5743,911)]
def c1119tree : CapTree := (.slab .leaf .leaf)
theorem c1119 : PaidIndex 36 1119 := by
  have sub : c1119bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps113u1.bounds)
  exact c1119tree.paid (domain := p113.wheel) (blocks := c1119bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(4400,714),(4436,720),(4482,727),(4536,734),(4620,743),(4690,757),(4746,768),(4806,777),(4846,782),(4892,787),(4900,789),(4958,798),(4974,801),(5000,805),(5012,807),(5082,816),(5090,817),(5136,824),(5176,828),(5186,831),(5250,839),(5252,840),(5310,850),(5370,860),(5450,869),(5516,877)]
def c1120tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1120 : PaidIndex 36 1120 := by
  have sub : c1120bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps113u1.bounds)
  exact c1120tree.paid (domain := p113.wheel) (blocks := c1120bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1120 (by decide +kernel)
def c1121bounds : List (ℕ × ℕ) := [(4246,690),(4326,700),(4396,713),(4458,725),(4542,735),(4640,749),(4646,752),(4690,757),(4728,764),(4734,765),(4772,770),(4806,777),(4860,783),(4924,792),(4980,802),(5042,811),(5126,822),(5222,835),(5299,849)]
def c1121tree : CapTree := (.slab .leaf .leaf)
theorem c1121 : PaidIndex 36 1121 := by
  have sub : c1121bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps113u1.bounds)
  exact c1121tree.paid (domain := p113.wheel) (blocks := c1121bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(4082,668),(4156,676),(4242,689),(4340,703),(4430,719),(4482,727),(4536,734),(4618,743),(4620,743),(4686,756),(4742,767),(4802,776),(4890,786),(4974,801),(5068,814),(5090,817)]
def c1122tree : CapTree := (.slab .leaf .leaf)
theorem c1122 : PaidIndex 36 1122 := by
  have sub : c1122bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps113u1.bounds)
  exact c1122tree.paid (domain := p113.wheel) (blocks := c1122bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4889,786)]
def c1123tree : CapTree := .leaf
theorem c1123 : PaidIndex 36 1123 := by
  have sub : c1123bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps113u1.bounds)
  exact c1123tree.paid (domain := p113.wheel) (blocks := c1123bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(3908,637),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4824,780)]
def c1124tree : CapTree := .leaf
theorem c1124 : PaidIndex 36 1124 := by
  have sub : c1124bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps113u1.bounds)
  exact c1124tree.paid (domain := p113.wheel) (blocks := c1124bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(3736,613),(3750,615),(3780,618),(3796,623),(3812,625),(3840,628),(3878,632),(3916,639),(3960,645),(3995,652),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4208,685),(4254,692),(4330,701),(4396,713),(4452,724),(4512,733),(4620,743),(4696,758)]
def c1125tree : CapTree := .leaf
theorem c1125 : PaidIndex 36 1125 := by
  have sub : c1125bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps113u1.bounds)
  exact c1125tree.paid (domain := p113.wheel) (blocks := c1125bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(3630,597),(3674,605),(3716,612),(3782,619),(3862,630),(3946,644),(3972,649),(3998,654),(4026,658),(4032,659),(4060,664),(4086,669),(4099,670),(4116,673),(4164,678),(4224,686),(4302,696),(4374,709),(4436,720),(4504,731),(4511,733)]
def c1126tree : CapTree := (.slab .leaf .leaf)
theorem c1126 : PaidIndex 36 1126 := by
  have sub : c1126bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps113u1.bounds)
  exact c1126tree.paid (domain := p113.wheel) (blocks := c1126bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(3504,577),(3552,587),(3618,595),(3680,606),(3752,616),(3820,626),(3840,628),(3878,632),(3932,642),(3939,643),(3976,651),(4026,658),(4070,666),(4126,674),(4202,683),(4298,695),(4333,702)]
def c1127tree : CapTree := (.slab .leaf .leaf)
theorem c1127 : PaidIndex 36 1127 := by
  have sub : c1127bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps113u1.bounds)
  exact c1127tree.paid (domain := p113.wheel) (blocks := c1127bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1127 (by decide +kernel)
def c1128bounds : List (ℕ × ℕ) := [(3347,556),(3376,562),(3416,567),(3458,574),(3518,581),(3576,591),(3656,601),(3668,604),(3704,609),(3744,614),(3750,615),(3786,620),(3796,623),(3862,630),(3924,641),(3995,652),(4052,663),(4116,673),(4162,678)]
def c1128tree : CapTree := (.slab .leaf .leaf)
theorem c1128 : PaidIndex 36 1128 := by
  have sub : c1128bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps113u1.bounds)
  exact c1128tree.paid (domain := p113.wheel) (blocks := c1128bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(3222,538),(3276,544),(3336,554),(3394,564),(3456,573),(3532,584),(3572,590),(3620,596),(3630,597),(3638,599),(3668,604),(3716,612),(3786,620),(3878,632),(3966,647),(3998,654)]
def c1129tree : CapTree := (.slab .leaf .leaf)
theorem c1129 : PaidIndex 36 1129 := by
  have sub : c1129bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps113u1.bounds)
  exact c1129tree.paid (domain := p113.wheel) (blocks := c1129bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(3116,518),(3156,527),(3204,534),(3260,542),(3332,552),(3376,562),(3394,564),(3416,567),(3444,571),(3458,574),(3497,576),(3500,576),(3542,585),(3578,592),(3632,598),(3684,607),(3752,616),(3834,627),(3841,629)]
def c1130tree : CapTree := (.slab .leaf .leaf)
theorem c1130 : PaidIndex 36 1130 := by
  have sub : c1130bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps113u1.bounds)
  exact c1130tree.paid (domain := p113.wheel) (blocks := c1130bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(2986,498),(3034,506),(3092,514),(3150,524),(3186,533),(3236,539),(3240,540),(3260,542),(3278,545),(3290,548),(3320,550),(3342,555),(3347,556),(3354,559),(3360,560),(3372,561),(3394,564),(3422,568),(3446,572),(3504,577),(3546,586),(3586,593),(3648,600),(3689,608)]
def c1131tree : CapTree := (.slab .leaf .leaf)
theorem c1131 : PaidIndex 36 1131 := by
  have sub : c1131bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps113u1.bounds)
  exact c1131tree.paid (domain := p113.wheel) (blocks := c1131bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(2874,481),(2934,489),(2990,499),(3056,509),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3229,539),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3544,586)]
def c1132tree : CapTree := (.slab .leaf .leaf)
theorem c1132 : PaidIndex 36 1132 := by
  have sub : c1132bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps113u1.bounds)
  exact c1132tree.paid (domain := p113.wheel) (blocks := c1132bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(2762,465),(2808,472),(2870,480),(2946,491),(3014,504),(3056,509),(3102,515),(3104,516),(3108,516),(3150,524),(3182,532),(3222,538),(3276,544),(3334,553),(3390,563),(3404,566)]
def c1133tree : CapTree := (.slab .leaf .leaf)
theorem c1133 : PaidIndex 36 1133 := by
  have sub : c1133bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps113u1.bounds)
  exact c1133tree.paid (domain := p113.wheel) (blocks := c1133bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1133 (by decide +kernel)
def c1134bounds : List (ℕ × ℕ) := [(2650,450),(2694,456),(2746,463),(2808,472),(2882,483),(2924,487),(2982,496),(2983,498),(3048,507),(3116,518),(3162,529),(3216,537),(3270,544)]
def c1134tree : CapTree := (.slab .leaf .leaf)
theorem c1134 : PaidIndex 36 1134 := by
  have sub : c1134bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps113u1.bounds)
  exact c1134tree.paid (domain := p113.wheel) (blocks := c1134bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(2532,430),(2556,433),(2586,437),(2604,442),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3141,524)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 36 1135 := by
  have sub : c1135bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps113u1.bounds)
  exact c1135tree.paid (domain := p113.wheel) (blocks := c1135bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(2450,413),(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3017,505)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 36 1136 := by
  have sub : c1136bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps113u1.bounds)
  exact c1136tree.paid (domain := p113.wheel) (blocks := c1136bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(2370,402),(2386,405),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2898,485)]
def c1137tree : CapTree := .leaf
theorem c1137 : PaidIndex 36 1137 := by
  have sub : c1137bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps113u1.bounds)
  exact c1137tree.paid (domain := p113.wheel) (blocks := c1137bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(2342,398),(2366,401),(2386,405),(2410,408),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2821,475)]
def c1138tree : CapTree := .leaf
theorem c1138 : PaidIndex 36 1138 := by
  have sub : c1138bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps113u1.bounds)
  exact c1138tree.paid (domain := p113.wheel) (blocks := c1138bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1138 (by decide +kernel)
def c1139bounds : List (ℕ × ℕ) := [(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2436,410),(2480,419),(2506,427),(2536,431),(2582,436),(2618,444),(2650,450),(2694,456),(2750,464),(2784,469)]
def c1139tree : CapTree := .leaf
theorem c1139 : PaidIndex 36 1139 := by
  have sub : c1139bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps113u1.bounds)
  exact c1139tree.paid (domain := p113.wheel) (blocks := c1139bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(2178,374),(2202,379),(2252,384),(2312,392),(2376,403),(2380,404),(2436,410),(2445,413),(2480,419),(2506,427),(2536,431),(2586,437),(2630,445),(2674,452)]
def c1140tree : CapTree := (.slab .leaf .leaf)
theorem c1140 : PaidIndex 36 1140 := by
  have sub : c1140bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps113u1.bounds)
  exact c1140tree.paid (domain := p113.wheel) (blocks := c1140bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(2100,362),(2136,368),(2178,374),(2238,382),(2310,391),(2312,392),(2350,399),(2360,400),(2430,409),(2483,420),(2532,430),(2569,436)]
def c1141tree : CapTree := (.slab .leaf .leaf)
theorem c1141 : PaidIndex 36 1141 := by
  have sub : c1141bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps113u1.bounds)
  exact c1141tree.paid (domain := p113.wheel) (blocks := c1141bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(2010,350),(2034,354),(2064,358),(2102,363),(2154,370),(2198,378),(2202,379),(2238,382),(2258,386),(2288,389),(2342,398),(2410,408),(2467,418)]
def c1142tree : CapTree := (.slab .leaf .leaf)
theorem c1142 : PaidIndex 36 1142 := by
  have sub : c1142bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps113u1.bounds)
  exact c1142tree.paid (domain := p113.wheel) (blocks := c1142bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1142 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1119, c1119⟩,⟨1120, c1120⟩,⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩,⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩,⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩,⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1143bounds : List (ℕ × ℕ) := [(1922,334),(1936,336),(1956,339),(1966,342),(1982,344),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2296,390),(2370,402)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 36 1143 := by
  have sub : c1143bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps113u1.bounds)
  exact c1143tree.paid (domain := p113.wheel) (blocks := c1143bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(1872,326),(1898,332),(1936,336),(1970,343),(2004,349),(2016,351),(2024,353),(2036,355),(2060,357),(2086,361),(2120,365),(2160,371),(2198,378),(2256,385),(2277,388)]
def c1144tree : CapTree := (.slab .leaf .leaf)
theorem c1144 : PaidIndex 36 1144 := by
  have sub : c1144bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps113u1.bounds)
  exact c1144tree.paid (domain := p113.wheel) (blocks := c1144bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1144 (by decide +kernel)
def c1145bounds : List (ℕ × ℕ) := [(1830,321),(1854,324),(1890,329),(1932,335),(1966,342),(1992,346),(2004,349),(2016,351),(2024,353),(2036,355),(2060,357),(2086,361),(2120,365),(2160,371),(2187,376)]
def c1145tree : CapTree := (.slab .leaf .leaf)
theorem c1145 : PaidIndex 36 1145 := by
  have sub : c1145bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps113u1.bounds)
  exact c1145tree.paid (domain := p113.wheel) (blocks := c1145bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(1784,313),(1812,316),(1830,321),(1854,324),(1890,329),(1932,335),(1940,337),(1958,340),(1966,342),(1970,343),(1978,344),(1988,345),(2000,348),(2010,350),(2020,352),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2158,371)]
def c1146tree : CapTree := (.slab .leaf .leaf)
theorem c1146 : PaidIndex 36 1146 := by
  have sub : c1146bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps113u1.bounds)
  exact c1146tree.paid (domain := p113.wheel) (blocks := c1146bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(1730,302),(1760,307),(1784,313),(1816,317),(1850,323),(1866,325),(1882,328),(1890,329),(1892,330),(1898,332),(1902,333),(1922,334),(1926,335),(1940,337),(1962,341),(1982,344),(2000,348),(2016,351),(2034,354),(2060,357),(2100,362),(2101,363)]
def c1147tree : CapTree := (.slab .leaf .leaf)
theorem c1147 : PaidIndex 36 1147 := by
  have sub : c1147bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps113u1.bounds)
  exact c1147tree.paid (domain := p113.wheel) (blocks := c1147bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(1662,291),(1692,296),(1726,301),(1760,307),(1784,313),(1806,315),(1820,318),(1828,320),(1850,323),(1851,324),(1876,327),(1892,330),(1898,332),(1902,333),(1932,335),(1933,336),(1958,340),(1982,344),(2004,349),(2018,352)]
def c1148tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1148 : PaidIndex 36 1148 := by
  have sub : c1148bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps113u1.bounds)
  exact c1148tree.paid (domain := p113.wheel) (blocks := c1148bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(1584,281),(1602,283),(1630,287),(1672,292),(1706,299),(1730,302),(1750,305),(1756,306),(1772,310),(1779,312),(1784,313),(1806,315),(1824,319),(1832,322),(1854,324),(1882,328),(1902,333),(1936,336),(1938,337)]
def c1149tree : CapTree := (.slab .leaf .leaf)
theorem c1149 : PaidIndex 36 1149 := by
  have sub : c1149bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps113u1.bounds)
  exact c1149tree.paid (domain := p113.wheel) (blocks := c1149bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1662,291),(1680,293),(1682,294),(1700,298),(1710,300),(1726,301),(1756,306),(1776,311),(1806,315),(1828,320),(1854,324),(1862,325)]
def c1150tree : CapTree := (.slab .leaf .leaf)
theorem c1150 : PaidIndex 36 1150 := by
  have sub : c1150bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps113u1.bounds)
  exact c1150tree.paid (domain := p113.wheel) (blocks := c1150bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(1488,259),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1788,314)]
def c1151tree : CapTree := .leaf
theorem c1151 : PaidIndex 36 1151 := by
  have sub : c1151bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps113u1.bounds)
  exact c1151tree.paid (domain := p113.wheel) (blocks := c1151bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1151 (by decide +kernel)
def c1152bounds : List (ℕ × ℕ) := [(1436,250),(1476,257),(1512,264),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1718,300)]
def c1152tree : CapTree := .leaf
theorem c1152 : PaidIndex 36 1152 := by
  have sub : c1152bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps113u1.bounds)
  exact c1152tree.paid (domain := p113.wheel) (blocks := c1152bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1152 (by decide +kernel)
def c1153bounds : List (ℕ × ℕ) := [(1370,240),(1410,246),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1650,289)]
def c1153tree : CapTree := .leaf
theorem c1153 : PaidIndex 36 1153 := by
  have sub : c1153bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1153bounds.Sublist Caps113u1.bounds)
  exact c1153tree.paid (domain := p113.wheel) (blocks := c1153bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1153 (by decide +kernel)
def c1154bounds : List (ℕ × ℕ) := [(1322,231),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1585,282)]
def c1154tree : CapTree := .leaf
theorem c1154 : PaidIndex 36 1154 := by
  have sub : c1154bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1154bounds.Sublist Caps113u1.bounds)
  exact c1154tree.paid (domain := p113.wheel) (blocks := c1154bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1154 (by decide +kernel)
def c1155bounds : List (ℕ × ℕ) := [(1268,223),(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1523,265)]
def c1155tree : CapTree := .leaf
theorem c1155 : PaidIndex 36 1155 := by
  have sub : c1155bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1155bounds.Sublist Caps113u1.bounds)
  exact c1155tree.paid (domain := p113.wheel) (blocks := c1155bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1155 (by decide +kernel)
def c1156bounds : List (ℕ × ℕ) := [(1218,214),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1463,256)]
def c1156tree : CapTree := .leaf
theorem c1156 : PaidIndex 36 1156 := by
  have sub : c1156bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1156bounds.Sublist Caps113u1.bounds)
  exact c1156tree.paid (domain := p113.wheel) (blocks := c1156bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1156 (by decide +kernel)
def c1157bounds : List (ℕ × ℕ) := [(1172,206),(1200,211),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1405,246)]
def c1157tree : CapTree := .leaf
theorem c1157 : PaidIndex 36 1157 := by
  have sub : c1157bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1157bounds.Sublist Caps113u1.bounds)
  exact c1157tree.paid (domain := p113.wheel) (blocks := c1157bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1157 (by decide +kernel)
def c1158bounds : List (ℕ × ℕ) := [(1124,199),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1350,236)]
def c1158tree : CapTree := .leaf
theorem c1158 : PaidIndex 36 1158 := by
  have sub : c1158bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1158bounds.Sublist Caps113u1.bounds)
  exact c1158tree.paid (domain := p113.wheel) (blocks := c1158bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1158 (by decide +kernel)
def c1159bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1296,227)]
def c1159tree : CapTree := .leaf
theorem c1159 : PaidIndex 36 1159 := by
  have sub : c1159bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1159bounds.Sublist Caps113u1.bounds)
  exact c1159tree.paid (domain := p113.wheel) (blocks := c1159bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1159 (by decide +kernel)
def c1160bounds : List (ℕ × ℕ) := [(1084,192),(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1262,221)]
def c1160tree : CapTree := .leaf
theorem c1160 : PaidIndex 36 1160 := by
  have sub : c1160bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1160bounds.Sublist Caps113u1.bounds)
  exact c1160tree.paid (domain := p113.wheel) (blocks := c1160bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1160 (by decide +kernel)
def c1161bounds : List (ℕ × ℕ) := [(1036,185),(1056,188),(1084,192),(1116,197),(1136,202),(1172,206),(1212,213),(1245,219)]
def c1161tree : CapTree := .leaf
theorem c1161 : PaidIndex 36 1161 := by
  have sub : c1161bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1161bounds.Sublist Caps113u1.bounds)
  exact c1161tree.paid (domain := p113.wheel) (blocks := c1161bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1161 (by decide +kernel)
def c1162bounds : List (ℕ × ℕ) := [(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1196,211)]
def c1162tree : CapTree := .leaf
theorem c1162 : PaidIndex 36 1162 := by
  have sub : c1162bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1162bounds.Sublist Caps113u1.bounds)
  exact c1162tree.paid (domain := p113.wheel) (blocks := c1162bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1162 (by decide +kernel)
def c1163bounds : List (ℕ × ℕ) := [(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1149,204)]
def c1163tree : CapTree := .leaf
theorem c1163 : PaidIndex 36 1163 := by
  have sub : c1163bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1163bounds.Sublist Caps113u1.bounds)
  exact c1163tree.paid (domain := p113.wheel) (blocks := c1163bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1163 (by decide +kernel)
def c1164bounds : List (ℕ × ℕ) := [(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1104,195)]
def c1164tree : CapTree := .leaf
theorem c1164 : PaidIndex 36 1164 := by
  have sub : c1164bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1164bounds.Sublist Caps113u1.bounds)
  exact c1164tree.paid (domain := p113.wheel) (blocks := c1164bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1164 (by decide +kernel)
def c1165bounds : List (ℕ × ℕ) := [(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1060,189)]
def c1165tree : CapTree := .leaf
theorem c1165 : PaidIndex 36 1165 := by
  have sub : c1165bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1165bounds.Sublist Caps113u1.bounds)
  exact c1165tree.paid (domain := p113.wheel) (blocks := c1165bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1165 (by decide +kernel)
def c1166bounds : List (ℕ × ℕ) := [(848,154),(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1018,182)]
def c1166tree : CapTree := .leaf
theorem c1166 : PaidIndex 36 1166 := by
  have sub : c1166bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1166bounds.Sublist Caps113u1.bounds)
  exact c1166tree.paid (domain := p113.wheel) (blocks := c1166bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1166 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1143, c1143⟩,⟨1144, c1144⟩,⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩,⟨1152, c1152⟩,⟨1153, c1153⟩,⟨1154, c1154⟩,⟨1155, c1155⟩,⟨1156, c1156⟩,⟨1157, c1157⟩,⟨1158, c1158⟩,⟨1159, c1159⟩,⟨1160, c1160⟩,⟨1161, c1161⟩,⟨1162, c1162⟩,⟨1163, c1163⟩,⟨1164, c1164⟩,⟨1165, c1165⟩,⟨1166, c1166⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1167bounds : List (ℕ × ℕ) := [(838,152),(848,154),(860,156),(872,158),(890,161),(908,164),(932,167),(966,172),(978,175)]
def c1167tree : CapTree := .leaf
theorem c1167 : PaidIndex 36 1167 := by
  have sub : c1167bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1167bounds.Sublist Caps113u1.bounds)
  exact c1167tree.paid (domain := p113.wheel) (blocks := c1167bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1167 (by decide +kernel)
def c1168bounds : List (ℕ × ℕ) := [(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(965,172)]
def c1168tree : CapTree := .leaf
theorem c1168 : PaidIndex 36 1168 := by
  have sub : c1168bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1168bounds.Sublist Caps113u1.bounds)
  exact c1168tree.paid (domain := p113.wheel) (blocks := c1168bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1168 (by decide +kernel)
def c1169bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(940,169)]
def c1169tree : CapTree := .leaf
theorem c1169 : PaidIndex 36 1169 := by
  have sub : c1169bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1169bounds.Sublist Caps113u1.bounds)
  exact c1169tree.paid (domain := p113.wheel) (blocks := c1169bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1169 (by decide +kernel)
def c1170bounds : List (ℕ × ℕ) := [(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(903,164)]
def c1170tree : CapTree := .leaf
theorem c1170 : PaidIndex 36 1170 := by
  have sub : c1170bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1170bounds.Sublist Caps113u1.bounds)
  exact c1170tree.paid (domain := p113.wheel) (blocks := c1170bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1170 (by decide +kernel)
def c1171bounds : List (ℕ × ℕ) := [(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(867,158)]
def c1171tree : CapTree := .leaf
theorem c1171 : PaidIndex 36 1171 := by
  have sub : c1171bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1171bounds.Sublist Caps113u1.bounds)
  exact c1171tree.paid (domain := p113.wheel) (blocks := c1171bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1171 (by decide +kernel)
def c1172bounds : List (ℕ × ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(833,152)]
def c1172tree : CapTree := .leaf
theorem c1172 : PaidIndex 36 1172 := by
  have sub : c1172bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1172bounds.Sublist Caps113u1.bounds)
  exact c1172tree.paid (domain := p113.wheel) (blocks := c1172bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1172 (by decide +kernel)
def c1173bounds : List (ℕ × ℕ) := [(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(800,145)]
def c1173tree : CapTree := .leaf
theorem c1173 : PaidIndex 36 1173 := by
  have sub : c1173bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1173bounds.Sublist Caps113u1.bounds)
  exact c1173tree.paid (domain := p113.wheel) (blocks := c1173bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1173 (by decide +kernel)
def c1174bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(769,141)]
def c1174tree : CapTree := .leaf
theorem c1174 : PaidIndex 36 1174 := by
  have sub : c1174bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1174bounds.Sublist Caps113u1.bounds)
  exact c1174tree.paid (domain := p113.wheel) (blocks := c1174bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1174 (by decide +kernel)
def c1175bounds : List (ℕ × ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(738,135)]
def c1175tree : CapTree := .leaf
theorem c1175 : PaidIndex 36 1175 := by
  have sub : c1175bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1175bounds.Sublist Caps113u1.bounds)
  exact c1175tree.paid (domain := p113.wheel) (blocks := c1175bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1175 (by decide +kernel)
def c1176bounds : List (ℕ × ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(709,131)]
def c1176tree : CapTree := .leaf
theorem c1176 : PaidIndex 36 1176 := by
  have sub : c1176bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1176bounds.Sublist Caps113u1.bounds)
  exact c1176tree.paid (domain := p113.wheel) (blocks := c1176bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1176 (by decide +kernel)
def c1177bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(681,127)]
def c1177tree : CapTree := .leaf
theorem c1177 : PaidIndex 36 1177 := by
  have sub : c1177bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1177bounds.Sublist Caps113u1.bounds)
  exact c1177tree.paid (domain := p113.wheel) (blocks := c1177bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1177 (by decide +kernel)
def c1178bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(654,121)]
def c1178tree : CapTree := .leaf
theorem c1178 : PaidIndex 36 1178 := by
  have sub : c1178bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1178bounds.Sublist Caps113u1.bounds)
  exact c1178tree.paid (domain := p113.wheel) (blocks := c1178bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1178 (by decide +kernel)
def c1179bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(629,116)]
def c1179tree : CapTree := .leaf
theorem c1179 : PaidIndex 36 1179 := by
  have sub : c1179bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1179bounds.Sublist Caps113u1.bounds)
  exact c1179tree.paid (domain := p113.wheel) (blocks := c1179bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1179 (by decide +kernel)
def c1180bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(604,113)]
def c1180tree : CapTree := .leaf
theorem c1180 : PaidIndex 36 1180 := by
  have sub : c1180bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1180bounds.Sublist Caps113u1.bounds)
  exact c1180tree.paid (domain := p113.wheel) (blocks := c1180bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1180 (by decide +kernel)
def c1181bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(580,109)]
def c1181tree : CapTree := .leaf
theorem c1181 : PaidIndex 36 1181 := by
  have sub : c1181bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1181bounds.Sublist Caps113u1.bounds)
  exact c1181tree.paid (domain := p113.wheel) (blocks := c1181bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1181 (by decide +kernel)
def c1182bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(518,98),(524,99),(534,100),(546,102),(560,105),(565,107)]
def c1182tree : CapTree := .leaf
theorem c1182 : PaidIndex 36 1182 := by
  have sub : c1182bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1182bounds.Sublist Caps113u1.bounds)
  exact c1182tree.paid (domain := p113.wheel) (blocks := c1182bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1182 (by decide +kernel)
def c1183bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(557,105)]
def c1183tree : CapTree := .leaf
theorem c1183 : PaidIndex 36 1183 := by
  have sub : c1183bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1183bounds.Sublist Caps113u1.bounds)
  exact c1183tree.paid (domain := p113.wheel) (blocks := c1183bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1183 (by decide +kernel)
def c1184bounds : List (ℕ × ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(535,101)]
def c1184tree : CapTree := .leaf
theorem c1184 : PaidIndex 36 1184 := by
  have sub : c1184bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1184bounds.Sublist Caps113u1.bounds)
  exact c1184tree.paid (domain := p113.wheel) (blocks := c1184bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1184 (by decide +kernel)
def c1185bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(514,97)]
def c1185tree : CapTree := .leaf
theorem c1185 : PaidIndex 36 1185 := by
  have sub : c1185bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1185bounds.Sublist Caps113u1.bounds)
  exact c1185tree.paid (domain := p113.wheel) (blocks := c1185bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1185 (by decide +kernel)
def c1186bounds : List (ℕ × ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(494,94)]
def c1186tree : CapTree := .leaf
theorem c1186 : PaidIndex 36 1186 := by
  have sub : c1186bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1186bounds.Sublist Caps113u1.bounds)
  exact c1186tree.paid (domain := p113.wheel) (blocks := c1186bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1186 (by decide +kernel)
def c1187bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(474,90)]
def c1187tree : CapTree := .leaf
theorem c1187 : PaidIndex 36 1187 := by
  have sub : c1187bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1187bounds.Sublist Caps113u1.bounds)
  exact c1187tree.paid (domain := p113.wheel) (blocks := c1187bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1187 (by decide +kernel)
def c1188bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(456,88)]
def c1188tree : CapTree := .leaf
theorem c1188 : PaidIndex 36 1188 := by
  have sub : c1188bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1188bounds.Sublist Caps113u1.bounds)
  exact c1188tree.paid (domain := p113.wheel) (blocks := c1188bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1188 (by decide +kernel)
def c1189bounds : List (ℕ × ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(438,83)]
def c1189tree : CapTree := .leaf
theorem c1189 : PaidIndex 36 1189 := by
  have sub : c1189bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1189bounds.Sublist Caps113u1.bounds)
  exact c1189tree.paid (domain := p113.wheel) (blocks := c1189bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1189 (by decide +kernel)
def c1190bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
def c1190tree : CapTree := .leaf
theorem c1190 : PaidIndex 36 1190 := by
  have sub : c1190bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1190bounds.Sublist Caps113u1.bounds)
  exact c1190tree.paid (domain := p113.wheel) (blocks := c1190bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1190 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1167, c1167⟩,⟨1168, c1168⟩,⟨1169, c1169⟩,⟨1170, c1170⟩,⟨1171, c1171⟩,⟨1172, c1172⟩,⟨1173, c1173⟩,⟨1174, c1174⟩,⟨1175, c1175⟩,⟨1176, c1176⟩,⟨1177, c1177⟩,⟨1178, c1178⟩,⟨1179, c1179⟩,⟨1180, c1180⟩,⟨1181, c1181⟩,⟨1182, c1182⟩,⟨1183, c1183⟩,⟨1184, c1184⟩,⟨1185, c1185⟩,⟨1186, c1186⟩,⟨1187, c1187⟩,⟨1188, c1188⟩,⟨1189, c1189⟩,⟨1190, c1190⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1191bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(421,80)]
def c1191tree : CapTree := .leaf
theorem c1191 : PaidIndex 36 1191 := by
  have sub : c1191bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1191bounds.Sublist Caps113u1.bounds)
  exact c1191tree.paid (domain := p113.wheel) (blocks := c1191bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1191 (by decide +kernel)
def c1192bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(404,78)]
def c1192tree : CapTree := .leaf
theorem c1192 : PaidIndex 36 1192 := by
  have sub : c1192bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1192bounds.Sublist Caps113u1.bounds)
  exact c1192tree.paid (domain := p113.wheel) (blocks := c1192bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1192 (by decide +kernel)
def c1193bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(388,74)]
def c1193tree : CapTree := .leaf
theorem c1193 : PaidIndex 36 1193 := by
  have sub : c1193bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1193bounds.Sublist Caps113u1.bounds)
  exact c1193tree.paid (domain := p113.wheel) (blocks := c1193bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1193 (by decide +kernel)
def c1194bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(373,72)]
def c1194tree : CapTree := .leaf
theorem c1194 : PaidIndex 36 1194 := by
  have sub : c1194bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1194bounds.Sublist Caps113u1.bounds)
  exact c1194tree.paid (domain := p113.wheel) (blocks := c1194bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1194 (by decide +kernel)
def c1195bounds : List (ℕ × ℕ) := [(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(358,69)]
def c1195tree : CapTree := .leaf
theorem c1195 : PaidIndex 36 1195 := by
  have sub : c1195bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1195bounds.Sublist Caps113u1.bounds)
  exact c1195tree.paid (domain := p113.wheel) (blocks := c1195bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1195 (by decide +kernel)
def c1196bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(344,66)]
def c1196tree : CapTree := .leaf
theorem c1196 : PaidIndex 36 1196 := by
  have sub : c1196bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1196bounds.Sublist Caps113u1.bounds)
  exact c1196tree.paid (domain := p113.wheel) (blocks := c1196bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1196 (by decide +kernel)
def c1197bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60),(318,62),(330,64)]
def c1197tree : CapTree := .leaf
theorem c1197 : PaidIndex 36 1197 := by
  have sub : c1197bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1197bounds.Sublist Caps113u1.bounds)
  exact c1197tree.paid (domain := p113.wheel) (blocks := c1197bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1197 (by decide +kernel)
def c1198bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(317,62)]
def c1198tree : CapTree := .leaf
theorem c1198 : PaidIndex 36 1198 := by
  have sub : c1198bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1198bounds.Sublist Caps113u1.bounds)
  exact c1198tree.paid (domain := p113.wheel) (blocks := c1198bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1198 (by decide +kernel)
def c1199bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(305,61)]
def c1199tree : CapTree := .leaf
theorem c1199 : PaidIndex 36 1199 := by
  have sub : c1199bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1199bounds.Sublist Caps113u1.bounds)
  exact c1199tree.paid (domain := p113.wheel) (blocks := c1199bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1199 (by decide +kernel)
def c1200bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(293,58)]
def c1200tree : CapTree := .leaf
theorem c1200 : PaidIndex 36 1200 := by
  have sub : c1200bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1200bounds.Sublist Caps113u1.bounds)
  exact c1200tree.paid (domain := p113.wheel) (blocks := c1200bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1200 (by decide +kernel)
def c1201bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(281,57)]
def c1201tree : CapTree := .leaf
theorem c1201 : PaidIndex 36 1201 := by
  have sub : c1201bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1201bounds.Sublist Caps113u1.bounds)
  exact c1201tree.paid (domain := p113.wheel) (blocks := c1201bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1201 (by decide +kernel)
def c1202bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54)]
def c1202tree : CapTree := .leaf
theorem c1202 : PaidIndex 36 1202 := by
  have sub : c1202bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1202bounds.Sublist Caps113u1.bounds)
  exact c1202tree.paid (domain := p113.wheel) (blocks := c1202bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1202 (by decide +kernel)
def c1203bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52)]
def c1203tree : CapTree := .leaf
theorem c1203 : PaidIndex 36 1203 := by
  have sub : c1203bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1203bounds.Sublist Caps113u1.bounds)
  exact c1203tree.paid (domain := p113.wheel) (blocks := c1203bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1203 (by decide +kernel)
def c1204bounds : List (ℕ × ℕ) := [(230,47),(242,49),(252,51),(253,52)]
def c1204tree : CapTree := .leaf
theorem c1204 : PaidIndex 36 1204 := by
  have sub : c1204bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1204bounds.Sublist Caps113u1.bounds)
  exact c1204tree.paid (domain := p113.wheel) (blocks := c1204bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1204 (by decide +kernel)
def c1205bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(249,51)]
def c1205tree : CapTree := .leaf
theorem c1205 : PaidIndex 36 1205 := by
  have sub : c1205bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1205bounds.Sublist Caps113u1.bounds)
  exact c1205tree.paid (domain := p113.wheel) (blocks := c1205bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1205 (by decide +kernel)
def c1206bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(240,48)]
def c1206tree : CapTree := .leaf
theorem c1206 : PaidIndex 36 1206 := by
  have sub : c1206bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1206bounds.Sublist Caps113u1.bounds)
  exact c1206tree.paid (domain := p113.wheel) (blocks := c1206bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1206 (by decide +kernel)
def c1207bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47)]
def c1207tree : CapTree := .leaf
theorem c1207 : PaidIndex 36 1207 := by
  have sub : c1207bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1207bounds.Sublist Caps113u1.bounds)
  exact c1207tree.paid (domain := p113.wheel) (blocks := c1207bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1207 (by decide +kernel)
def c1208bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(221,47)]
def c1208tree : CapTree := .leaf
theorem c1208 : PaidIndex 36 1208 := by
  have sub : c1208bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1208bounds.Sublist Caps113u1.bounds)
  exact c1208tree.paid (domain := p113.wheel) (blocks := c1208bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1208 (by decide +kernel)
def c1209bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(212,44)]
def c1209tree : CapTree := .leaf
theorem c1209 : PaidIndex 36 1209 := by
  have sub : c1209bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1209bounds.Sublist Caps113u1.bounds)
  exact c1209tree.paid (domain := p113.wheel) (blocks := c1209bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1209 (by decide +kernel)
def c1210bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(204,43)]
def c1210tree : CapTree := .leaf
theorem c1210 : PaidIndex 36 1210 := by
  have sub : c1210bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1210bounds.Sublist Caps113u1.bounds)
  exact c1210tree.paid (domain := p113.wheel) (blocks := c1210bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1210 (by decide +kernel)
def c1211bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41)]
def c1211tree : CapTree := .leaf
theorem c1211 : PaidIndex 36 1211 := by
  have sub : c1211bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1211bounds.Sublist Caps113u1.bounds)
  exact c1211tree.paid (domain := p113.wheel) (blocks := c1211bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1211 (by decide +kernel)
def c1212bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(193,41)]
def c1212tree : CapTree := .leaf
theorem c1212 : PaidIndex 36 1212 := by
  have sub : c1212bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1212bounds.Sublist Caps113u1.bounds)
  exact c1212tree.paid (domain := p113.wheel) (blocks := c1212bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1212 (by decide +kernel)
def c1213bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(188,40)]
def c1213tree : CapTree := .leaf
theorem c1213 : PaidIndex 36 1213 := by
  have sub : c1213bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1213bounds.Sublist Caps113u1.bounds)
  exact c1213tree.paid (domain := p113.wheel) (blocks := c1213bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1213 (by decide +kernel)
def c1214bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(181,38)]
def c1214tree : CapTree := .leaf
theorem c1214 : PaidIndex 36 1214 := by
  have sub : c1214bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1214bounds.Sublist Caps113u1.bounds)
  exact c1214tree.paid (domain := p113.wheel) (blocks := c1214bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1214 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1191, c1191⟩,⟨1192, c1192⟩,⟨1193, c1193⟩,⟨1194, c1194⟩,⟨1195, c1195⟩,⟨1196, c1196⟩,⟨1197, c1197⟩,⟨1198, c1198⟩,⟨1199, c1199⟩,⟨1200, c1200⟩,⟨1201, c1201⟩,⟨1202, c1202⟩,⟨1203, c1203⟩,⟨1204, c1204⟩,⟨1205, c1205⟩,⟨1206, c1206⟩,⟨1207, c1207⟩,⟨1208, c1208⟩,⟨1209, c1209⟩,⟨1210, c1210⟩,⟨1211, c1211⟩,⟨1212, c1212⟩,⟨1213, c1213⟩,⟨1214, c1214⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow36Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1215bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(174,37)]
def c1215tree : CapTree := .leaf
theorem c1215 : PaidIndex 36 1215 := by
  have sub : c1215bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1215bounds.Sublist Caps113u1.bounds)
  exact c1215tree.paid (domain := p113.wheel) (blocks := c1215bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1215 (by decide +kernel)
def c1216bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(167,36)]
def c1216tree : CapTree := .leaf
theorem c1216 : PaidIndex 36 1216 := by
  have sub : c1216bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1216bounds.Sublist Caps113u1.bounds)
  exact c1216tree.paid (domain := p113.wheel) (blocks := c1216bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1216 (by decide +kernel)
def c1217bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(160,35)]
def c1217tree : CapTree := .leaf
theorem c1217 : PaidIndex 36 1217 := by
  have sub : c1217bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1217bounds.Sublist Caps113u1.bounds)
  exact c1217tree.paid (domain := p113.wheel) (blocks := c1217bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1217 (by decide +kernel)
def c1218bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(154,33)]
def c1218tree : CapTree := .leaf
theorem c1218 : PaidIndex 36 1218 := by
  have sub : c1218bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1218bounds.Sublist Caps113u1.bounds)
  exact c1218tree.paid (domain := p113.wheel) (blocks := c1218bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1218 (by decide +kernel)
def c1219bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(148,32)]
def c1219tree : CapTree := .leaf
theorem c1219 : PaidIndex 36 1219 := by
  have sub : c1219bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1219bounds.Sublist Caps113u1.bounds)
  exact c1219tree.paid (domain := p113.wheel) (blocks := c1219bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1219 (by decide +kernel)
def c1220bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(142,31)]
def c1220tree : CapTree := .leaf
theorem c1220 : PaidIndex 36 1220 := by
  have sub : c1220bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1220bounds.Sublist Caps113u1.bounds)
  exact c1220tree.paid (domain := p113.wheel) (blocks := c1220bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1220 (by decide +kernel)
def c1221bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(137,30)]
def c1221tree : CapTree := .leaf
theorem c1221 : PaidIndex 36 1221 := by
  have sub : c1221bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1221bounds.Sublist Caps113u1.bounds)
  exact c1221tree.paid (domain := p113.wheel) (blocks := c1221bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1221 (by decide +kernel)
def c1222bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(131,29)]
def c1222tree : CapTree := .leaf
theorem c1222 : PaidIndex 36 1222 := by
  have sub : c1222bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1222bounds.Sublist Caps113u1.bounds)
  exact c1222tree.paid (domain := p113.wheel) (blocks := c1222bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1222 (by decide +kernel)
def c1223bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27)]
def c1223tree : CapTree := .leaf
theorem c1223 : PaidIndex 36 1223 := by
  have sub : c1223bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1223bounds.Sublist Caps113u1.bounds)
  exact c1223tree.paid (domain := p113.wheel) (blocks := c1223bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1223 (by decide +kernel)
def c1224bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(121,27)]
def c1224tree : CapTree := .leaf
theorem c1224 : PaidIndex 36 1224 := by
  have sub : c1224bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1224bounds.Sublist Caps113u1.bounds)
  exact c1224tree.paid (domain := p113.wheel) (blocks := c1224bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1224 (by decide +kernel)
def c1225bounds : List (ℕ × ℕ) := [(110,24),(114,25),(116,26)]
def c1225tree : CapTree := .leaf
theorem c1225 : PaidIndex 36 1225 := by
  have sub : c1225bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1225bounds.Sublist Caps113u1.bounds)
  exact c1225tree.paid (domain := p113.wheel) (blocks := c1225bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1225 (by decide +kernel)
def c1226bounds : List (ℕ × ℕ) := [(110,24),(113,25)]
def c1226tree : CapTree := .leaf
theorem c1226 : PaidIndex 36 1226 := by
  have sub : c1226bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1226bounds.Sublist Caps113u1.bounds)
  exact c1226tree.paid (domain := p113.wheel) (blocks := c1226bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1226 (by decide +kernel)
def c1227bounds : List (ℕ × ℕ) := [(100,23),(110,24),(112,25)]
def c1227tree : CapTree := .leaf
theorem c1227 : PaidIndex 36 1227 := by
  have sub : c1227bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1227bounds.Sublist Caps113u1.bounds)
  exact c1227tree.paid (domain := p113.wheel) (blocks := c1227bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1227 (by decide +kernel)
def c1228bounds : List (ℕ × ℕ) := [(94,22),(100,23),(107,24)]
def c1228tree : CapTree := .leaf
theorem c1228 : PaidIndex 36 1228 := by
  have sub : c1228bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1228bounds.Sublist Caps113u1.bounds)
  exact c1228tree.paid (domain := p113.wheel) (blocks := c1228bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1228 (by decide +kernel)
def c1229bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(103,24)]
def c1229tree : CapTree := .leaf
theorem c1229 : PaidIndex 36 1229 := by
  have sub : c1229bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1229bounds.Sublist Caps113u1.bounds)
  exact c1229tree.paid (domain := p113.wheel) (blocks := c1229bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1229 (by decide +kernel)
def c1230bounds : List (ℕ × ℕ) := [(90,21),(94,22),(99,23)]
def c1230tree : CapTree := .leaf
theorem c1230 : PaidIndex 36 1230 := by
  have sub : c1230bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1230bounds.Sublist Caps113u1.bounds)
  exact c1230tree.paid (domain := p113.wheel) (blocks := c1230bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1230 (by decide +kernel)
def c1304bounds : List (ℕ × ℕ) := [(7,3)]
def c1304tree : CapTree := (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf))))
theorem c1304 : PaidIndex 36 1304 := by
  have sub : c1304bounds ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : c1304bounds.Sublist Caps113u1.bounds)
  exact c1304tree.paid (domain := p113.wheel) (blocks := c1304bounds) (fun c h => Caps113u1.sound c (sub h)) 36 1304 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 36 j } := [⟨1215, c1215⟩,⟨1216, c1216⟩,⟨1217, c1217⟩,⟨1218, c1218⟩,⟨1219, c1219⟩,⟨1220, c1220⟩,⟨1221, c1221⟩,⟨1222, c1222⟩,⟨1223, c1223⟩,⟨1224, c1224⟩,⟨1225, c1225⟩,⟨1226, c1226⟩,⟨1227, c1227⟩,⟨1228, c1228⟩,⟨1229, c1229⟩,⟨1230, c1230⟩,⟨1304, c1304⟩]
def batch : PaidBatch 36 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 17 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow36Part07

namespace LegendreP2.Proofs.H25.Wheel36
def batch : PaidBatch 36 := LayerRow36.batch |>.merge WheelTables.WheelRow36Part00.batch |>.merge WheelTables.WheelRow36Part01.batch |>.merge WheelTables.WheelRow36Part02.batch |>.merge WheelTables.WheelRow36Part03.batch |>.merge WheelTables.WheelRow36Part04.batch |>.merge WheelTables.WheelRow36Part05.batch |>.merge WheelTables.WheelRow36Part06.batch |>.merge WheelTables.WheelRow36Part07.batch
def slots : List ℕ := [1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1286, 1287, 1295, 1296, 1297, 1298, 1304, 1305, 1306]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 36 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 193 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel36
