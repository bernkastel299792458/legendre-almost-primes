import CapsGroup109
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c942bounds : List (ℕ × ℕ) := [(52410,7243),(53130,7331),(53775,7433),(54525,7523),(55410,7629),(56370,7753),(57465,7885),(58650,8038),(59940,8204),(60660,8291),(61245,8368),(61470,8387),(61920,8447),(62190,8476),(62760,8543),(63600,8658),(64545,8775),(65580,8904),(66615,9046),(67800,9189),(69120,9354),(70590,9535),(72210,9734)]
def c942tree : CapTree := (.slab .leaf .leaf)
theorem c942 : PaidIndex 31 942 := by
  have sub : c942bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c942bounds.Sublist Caps109u15.bounds)
  exact c942tree.paid (domain := p109.wheel) (blocks := c942bounds) (fun c h => Caps109u15.sound c (sub h)) 31 942 (by decide +kernel)
def c943bounds : List (ℕ × ℕ) := [(50565,7011),(51180,7083),(51840,7168),(52590,7262),(53355,7367),(54120,7473),(55020,7580),(55980,7707),(57075,7842),(58350,7995),(58500,8019),(58995,8081),(59550,8148),(59730,8171),(60090,8216),(60135,8224),(60795,8306),(61530,8395),(62445,8499),(63315,8625),(64230,8745),(65325,8873),(66465,9022),(67755,9180),(69150,9360),(69750,9430)]
def c943tree : CapTree := (.slab .leaf .leaf)
theorem c943 : PaidIndex 31 943 := by
  have sub : c943bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c943bounds.Sublist Caps109u15.bounds)
  exact c943tree.paid (domain := p109.wheel) (blocks := c943bounds) (fun c h => Caps109u15.sound c (sub h)) 31 943 (by decide +kernel)
def c944bounds : List (ℕ × ℕ) := [(49380,6861),(49830,6922),(50280,6984),(50835,7048),(51525,7127),(52320,7224),(53145,7335),(53955,7451),(54885,7563),(55890,7693),(57045,7836),(57135,7846),(57570,7898),(58065,7958),(58080,7960),(58590,8029),(59115,8100),(59730,8171),(60390,8259),(61125,8349),(61935,8451),(62895,8561),(63870,8696),(64860,8828),(66000,8968),(67290,9126),(67365,9132)]
def c944tree : CapTree := (.slab .leaf .leaf)
theorem c944 : PaidIndex 31 944 := by
  have sub : c944bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c944bounds.Sublist Caps109u15.bounds)
  exact c944tree.paid (domain := p109.wheel) (blocks := c944bounds) (fun c h => Caps109u15.sound c (sub h)) 31 944 (by decide +kernel)
def c945bounds : List (ℕ × ℕ) := [(48765,6786),(49110,6839),(49530,6885),(49995,6946),(50565,7011),(51210,7089),(51945,7182),(52755,7285),(53580,7397),(54450,7512),(55440,7633),(56445,7759),(56520,7774),(56760,7790),(56835,7805),(57195,7858),(57675,7909),(58230,7976),(58770,8050),(59385,8127),(60000,8213),(60750,8296),(61575,8402),(62535,8516),(63510,8649),(64575,8783),(65730,8929),(65820,8941)]
def c945tree : CapTree := (.slab .leaf .leaf)
theorem c945 : PaidIndex 31 945 := by
  have sub : c945bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c945bounds.Sublist Caps109u15.bounds)
  exact c945tree.paid (domain := p109.wheel) (blocks := c945bounds) (fun c h => Caps109u15.sound c (sub h)) 31 945 (by decide +kernel)
def c946bounds : List (ℕ × ℕ) := [(47205,6575),(47550,6633),(48030,6683),(48525,6752),(48960,6821),(49500,6881),(50070,6958),(50775,7036),(51570,7136),(52485,7248),(53400,7374),(54345,7506),(54450,7512),(54675,7547),(54960,7577),(55260,7617),(55455,7638),(55620,7657),(55995,7710),(56115,7724),(56460,7761),(57000,7826),(57585,7901),(58245,7980),(58950,8074),(59730,8171),(60570,8279),(61530,8395),(62610,8526),(63690,8674),(64860,8828),(65055,8853)]
def c946tree : CapTree := (.slab .leaf .leaf)
theorem c946 : PaidIndex 31 946 := by
  have sub : c946bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c946bounds.Sublist Caps109u15.bounds)
  exact c946tree.paid (domain := p109.wheel) (blocks := c946bounds) (fun c h => Caps109u15.sound c (sub h)) 31 946 (by decide +kernel)
def c947bounds : List (ℕ × ℕ) := [(45570,6369),(45960,6416),(46350,6470),(46815,6527),(47280,6591),(47790,6658),(48330,6727),(48855,6804),(49485,6879),(50115,6967),(50910,7055),(51840,7168),(52680,7274),(52845,7299),(52935,7314),(53220,7351),(53475,7388),(53730,7423),(53880,7441),(54015,7460),(54225,7484),(54315,7501),(54645,7540),(55080,7588),(55515,7647),(55980,7707),(56505,7771),(57135,7846),(57870,7933),(58620,8034),(59490,8139),(60390,8259),(61455,8384),(62640,8532),(62835,8549)]
def c947tree : CapTree := (.slab .leaf .leaf)
theorem c947 : PaidIndex 31 947 := by
  have sub : c947bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c947bounds.Sublist Caps109u15.bounds)
  exact c947tree.paid (domain := p109.wheel) (blocks := c947bounds) (fun c h => Caps109u15.sound c (sub h)) 31 947 (by decide +kernel)
def c948bounds : List (ℕ × ℕ) := [(43980,6163),(44220,6198),(44550,6231),(44790,6275),(45090,6313),(45450,6356),(45900,6405),(46350,6470),(46845,6533),(47340,6600),(47895,6673),(48510,6747),(49095,6837),(49815,6920),(50610,7019),(50775,7036),(50910,7055),(51120,7075),(51360,7104),(51555,7133),(51615,7139),(51900,7172),(52200,7212),(52395,7241),(52560,7256),(52890,7306),(53265,7352),(53625,7404),(53970,7453),(54330,7502),(54690,7549),(55140,7600),(55650,7662),(56205,7734),(56880,7811),(57630,7904),(58440,8009),(59355,8123),(60330,8249),(60690,8295)]
def c948tree : CapTree := (.slab .leaf .leaf)
theorem c948 : PaidIndex 31 948 := by
  have sub : c948bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c948bounds.Sublist Caps109u15.bounds)
  exact c948tree.paid (domain := p109.wheel) (blocks := c948bounds) (fun c h => Caps109u15.sound c (sub h)) 31 948 (by decide +kernel)
def c949bounds : List (ℕ × ℕ) := [(42420,5967),(42585,5990),(42750,6012),(42945,6035),(43155,6064),(43380,6092),(43575,6124),(43920,6153),(44280,6201),(44670,6251),(45060,6307),(45480,6363),(45990,6420),(46575,6492),(47220,6577),(47850,6668),(48540,6755),(49245,6852),(49365,6859),(49830,6922),(50040,6953),(50280,6984),(50625,7023),(50835,7048),(51525,7127),(52320,7224),(53070,7327),(53145,7335),(53475,7388),(53895,7444),(53955,7451),(54330,7502),(54480,7519),(54885,7563),(55470,7640),(56130,7724),(56910,7816),(57780,7923),(58620,8034)]
def c949tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c949 : PaidIndex 31 949 := by
  have sub : c949bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c949bounds.Sublist Caps109u15.bounds)
  exact c949tree.paid (domain := p109.wheel) (blocks := c949bounds) (fun c h => Caps109u15.sound c (sub h)) 31 949 (by decide +kernel)
def c950bounds : List (ℕ × ℕ) := [(40980,5777),(41100,5793),(41220,5809),(41400,5826),(41535,5853),(41655,5870),(41775,5889),(41955,5905),(42135,5931),(42360,5956),(42570,5989),(42810,6017),(43065,6052),(43365,6089),(43635,6130),(44010,6169),(44430,6221),(44805,6281),(45285,6334),(45855,6402),(46500,6483),(47190,6574),(47550,6633),(47880,6670),(47910,6676),(48315,6724),(48615,6769),(48720,6782),(48930,6819),(49110,6839),(49635,6894),(50115,6967),(50775,7036),(51195,7086),(51540,7129),(51600,7138),(52020,7194),(52380,7236),(52500,7250),(52635,7269),(52950,7317),(53445,7382),(53955,7451),(54525,7523),(55140,7600),(55815,7688),(56610,7777)]
def c950tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c950 : PaidIndex 31 950 := by
  have sub : c950bounds ⊆ Caps109u15.bounds := List.Sublist.subset (by decide +kernel : c950bounds.Sublist Caps109u15.bounds)
  exact c950tree.paid (domain := p109.wheel) (blocks := c950bounds) (fun c h => Caps109u15.sound c (sub h)) 31 950 (by decide +kernel)
def c951bounds : List (ℕ × ℕ) := [(40070,5598),(40710,5678),(41370,5766),(42140,5862),(42980,5970),(43950,6090),(44990,6226),(46170,6375),(46210,6381),(46830,6456),(47270,6522),(47460,6543),(48180,6631),(48930,6730),(49740,6837),(50640,6950),(51630,7075),(52790,7214),(54030,7376),(54680,7461)]
def c951tree : CapTree := (.slab .leaf .leaf)
theorem c951 : PaidIndex 31 951 := by
  have sub : c951bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c951bounds.Sublist Caps109u10.bounds)
  exact c951tree.paid (domain := p109.wheel) (blocks := c951bounds) (fun c h => Caps109u10.sound c (sub h)) 31 951 (by decide +kernel)
def c952bounds : List (ℕ × ℕ) := [(39620,5541),(40230,5619),(40970,5706),(41740,5811),(42590,5921),(43560,6038),(44620,6178),(45680,6313),(45690,6316),(46280,6390),(46960,6474),(47670,6566),(48480,6668),(49320,6779),(50220,6898),(51250,7024),(52400,7168),(52810,7219)]
def c952tree : CapTree := (.slab .leaf .leaf)
theorem c952 : PaidIndex 31 952 := by
  have sub : c952bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c952bounds.Sublist Caps109u10.bounds)
  exact c952tree.paid (domain := p109.wheel) (blocks := c952bounds) (fun c h => Caps109u10.sound c (sub h)) 31 952 (by decide +kernel)
def c953bounds : List (ℕ × ℕ) := [(38780,5424),(39370,5506),(39990,5590),(40710,5678),(41530,5781),(42400,5897),(43370,6021),(44430,6158),(44640,6180),(45160,6248),(45180,6250),(45780,6326),(46460,6411),(47140,6505),(47990,6601),(48850,6720),(49750,6840),(50770,6966),(51920,7108),(52200,7143)]
def c953tree : CapTree := (.slab .leaf .leaf)
theorem c953 : PaidIndex 31 953 := by
  have sub : c953bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c953bounds.Sublist Caps109u10.bounds)
  exact c953tree.paid (domain := p109.wheel) (blocks := c953bounds) (fun c h => Caps109u10.sound c (sub h)) 31 953 (by decide +kernel)
def c954bounds : List (ℕ × ℕ) := [(37350,5246),(37860,5307),(38390,5380),(38960,5454),(39570,5534),(40260,5622),(41070,5721),(41970,5836),(42950,5964),(43030,5976),(43430,6030),(43920,6086),(44010,6103),(44140,6120),(44410,6155),(44960,6222),(45480,6299),(46130,6373),(46870,6463),(47670,6566),(48540,6678),(49480,6802),(50510,6933),(51010,6999)]
def c954tree : CapTree := (.slab .leaf .leaf)
theorem c954 : PaidIndex 31 954 := by
  have sub : c954bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c954bounds.Sublist Caps109u10.bounds)
  exact c954tree.paid (domain := p109.wheel) (blocks := c954bounds) (fun c h => Caps109u10.sound c (sub h)) 31 954 (by decide +kernel)
def c955bounds : List (ℕ × ℕ) := [(36050,5082),(36440,5133),(36930,5187),(37460,5258),(38020,5333),(38660,5413),(39360,5504),(40120,5604),(41000,5711),(41550,5785),(41960,5834),(41970,5836),(42350,5890),(42650,5928),(42810,5946),(43250,6011),(43770,6072),(44350,6145),(44990,6226),(45690,6316),(46480,6413),(47320,6526),(48310,6644),(49260,6772)]
def c955tree : CapTree := (.slab .leaf .leaf)
theorem c955 : PaidIndex 31 955 := by
  have sub : c955bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c955bounds.Sublist Caps109u10.bounds)
  exact c955tree.paid (domain := p109.wheel) (blocks := c955bounds) (fun c h => Caps109u10.sound c (sub h)) 31 955 (by decide +kernel)
def c956bounds : List (ℕ × ℕ) := [(34930,4929),(35370,4988),(35810,5052),(36310,5115),(36930,5187),(37600,5275),(38320,5371),(39100,5474),(39940,5584),(40180,5610),(40560,5660),(40920,5705),(41010,5713),(41220,5747),(41510,5777),(42050,5846),(42600,5923),(43190,6001),(43840,6083),(44590,6173),(45390,6281),(46290,6392),(47250,6520),(47580,6559)]
def c956tree : CapTree := (.slab .leaf .leaf)
theorem c956 : PaidIndex 31 956 := by
  have sub : c956bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c956bounds.Sublist Caps109u10.bounds)
  exact c956tree.paid (domain := p109.wheel) (blocks := c956bounds) (fun c h => Caps109u10.sound c (sub h)) 31 956 (by decide +kernel)
def c957bounds : List (ℕ × ℕ) := [(33710,4767),(34080,4816),(34480,4869),(34920,4926),(35370,4988),(35810,5052),(36310,5115),(36930,5187),(37600,5275),(38330,5372),(38730,5422),(38970,5456),(39110,5476),(39240,5490),(39550,5528),(39830,5566),(39850,5571),(40200,5613),(40600,5664),(41050,5720),(41540,5783),(42080,5853),(42670,5928),(43260,6012),(43970,6094),(44740,6195),(45540,6303),(45960,6354)]
def c957tree : CapTree := (.slab .leaf .leaf)
theorem c957 : PaidIndex 31 957 := by
  have sub : c957bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c957bounds.Sublist Caps109u10.bounds)
  exact c957tree.paid (domain := p109.wheel) (blocks := c957bounds) (fun c h => Caps109u10.sound c (sub h)) 31 957 (by decide +kernel)
def c958bounds : List (ℕ × ℕ) := [(32500,4615),(32720,4649),(33000,4681),(33310,4722),(33700,4766),(34110,4820),(34590,4879),(35110,4949),(35600,5024),(36120,5094),(36750,5166),(37350,5246),(37460,5258),(37540,5269),(37770,5296),(38000,5329),(38230,5360),(38250,5361),(38490,5390),(38520,5396),(38830,5435),(39170,5478),(39540,5525),(39910,5579),(40360,5631),(40800,5694),(41290,5756),(41920,5826),(42520,5915),(43180,5999),(43960,6092),(44390,6151)]
def c958tree : CapTree := (.slab .leaf .leaf)
theorem c958 : PaidIndex 31 958 := by
  have sub : c958bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c958bounds.Sublist Caps109u10.bounds)
  exact c958tree.paid (domain := p109.wheel) (blocks := c958bounds) (fun c h => Caps109u10.sound c (sub h)) 31 958 (by decide +kernel)
def c959bounds : List (ℕ × ℕ) := [(31420,4472),(31640,4506),(31860,4536),(32140,4570),(32430,4610),(32730,4651),(33100,4695),(33510,4748),(34000,4807),(34560,4877),(35160,4957),(35760,5043),(36050,5082),(36160,5099),(36310,5115),(36420,5129),(36450,5136),(36680,5155),(36930,5187),(37150,5223),(37190,5229),(37440,5254),(37770,5296),(38090,5342),(38460,5387),(38850,5437),(39290,5494),(39720,5557),(40220,5617),(40760,5689),(41370,5766),(42070,5851),(42840,5951),(42870,5955)]
def c959tree : CapTree := (.slab .leaf .leaf)
theorem c959 : PaidIndex 31 959 := by
  have sub : c959bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c959bounds.Sublist Caps109u10.bounds)
  exact c959tree.paid (domain := p109.wheel) (blocks := c959bounds) (fun c h => Caps109u10.sound c (sub h)) 31 959 (by decide +kernel)
def c960bounds : List (ℕ × ℕ) := [(30320,4337),(30530,4362),(30800,4392),(31120,4431),(31460,4477),(31770,4525),(32140,4570),(32550,4624),(33000,4681),(33500,4747),(34100,4818),(34790,4906),(34920,4926),(35130,4953),(35320,4983),(35460,5004),(35530,5010),(35730,5039),(35940,5067),(36160,5099),(36420,5129),(36750,5166),(37100,5212),(37490,5263),(37920,5317),(38390,5380),(38900,5445),(39460,5519),(40070,5598),(40740,5683),(41400,5771)]
def c960tree : CapTree := (.slab .leaf .leaf)
theorem c960 : PaidIndex 31 960 := by
  have sub : c960bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c960bounds.Sublist Caps109u10.bounds)
  exact c960tree.paid (domain := p109.wheel) (blocks := c960bounds) (fun c h => Caps109u10.sound c (sub h)) 31 960 (by decide +kernel)
def c961bounds : List (ℕ × ℕ) := [(29280,4196),(29380,4214),(29480,4228),(29620,4243),(29790,4262),(29980,4288),(30180,4315),(30400,4344),(30660,4376),(30910,4412),(31230,4449),(31550,4495),(31880,4540),(32300,4589),(32720,4649),(33220,4709),(33640,4761),(33740,4773),(33780,4782),(33880,4789),(34020,4809),(34200,4829),(34350,4854),(34410,4861),(34550,4875),(34730,4899),(34750,4904),(34980,4933),(35210,4964),(35430,4998),(35620,5028),(35830,5056),(36070,5086),(36350,5119),(36700,5159),(37090,5209),(37520,5264),(37980,5324),(38490,5390),(39010,5463),(39590,5537),(39990,5590)]
def c961tree : CapTree := (.slab .leaf .leaf)
theorem c961 : PaidIndex 31 961 := by
  have sub : c961bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c961bounds.Sublist Caps109u10.bounds)
  exact c961tree.paid (domain := p109.wheel) (blocks := c961bounds) (fun c h => Caps109u10.sound c (sub h)) 31 961 (by decide +kernel)
def c962bounds : List (ℕ × ℕ) := [(28300,4066),(28420,4083),(28530,4099),(28650,4117),(28780,4134),(28920,4152),(29050,4173),(29250,4192),(29420,4220),(29680,4245),(29940,4282),(30220,4319),(30510,4359),(30870,4402),(31260,4455),(31660,4510),(32130,4569),(32480,4613),(32530,4622),(32560,4628),(32590,4633),(32610,4636),(32640,4640),(32700,4645),(32730,4651),(32780,4657),(32890,4664),(32990,4680),(33090,4693),(33210,4706),(33220,4709),(33330,4725),(33450,4742),(33560,4752),(33630,4760),(33870,4786),(34110,4820),(34350,4854),(34630,4888),(34920,4926),(35230,4968),(35550,5013),(35840,5058),(36160,5099),(36590,5146),(37080,5207),(37620,5277),(38140,5352),(38620,5408)]
def c962tree : CapTree := (.slab .leaf .leaf)
theorem c962 : PaidIndex 31 962 := by
  have sub : c962bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c962bounds.Sublist Caps109u10.bounds)
  exact c962tree.paid (domain := p109.wheel) (blocks := c962bounds) (fun c h => Caps109u10.sound c (sub h)) 31 962 (by decide +kernel)
def c963bounds : List (ℕ × ℕ) := [(27330,3942),(27450,3956),(27590,3973),(27720,3991),(27860,4012),(28020,4032),(28240,4056),(28440,4087),(28650,4117),(28840,4146),(29050,4173),(29320,4204),(29650,4244),(30000,4292),(30380,4341),(30840,4397),(31360,4463),(31420,4472),(31500,4484),(31550,4495),(31590,4502),(31650,4508),(31700,4518),(31770,4525),(31850,4535),(31870,4539),(31920,4545),(32050,4556),(32160,4573),(32300,4589),(32430,4610),(32560,4628),(32710,4647),(32910,4668),(33120,4697),(33330,4725),(33600,4756),(33940,4796),(34270,4844),(34650,4889),(35070,4945),(35460,5004),(35850,5060),(36320,5117),(36870,5183),(37300,5241)]
def c963tree : CapTree := (.slab .leaf .leaf)
theorem c963 : PaidIndex 31 963 := by
  have sub : c963bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c963bounds.Sublist Caps109u10.bounds)
  exact c963tree.paid (domain := p109.wheel) (blocks := c963bounds) (fun c h => Caps109u10.sound c (sub h)) 31 963 (by decide +kernel)
def c964bounds : List (ℕ × ℕ) := [(26470,3820),(26610,3837),(26760,3859),(26890,3880),(27060,3898),(27220,3925),(27390,3947),(27590,3973),(27780,4001),(28000,4028),(28270,4061),(28530,4099),(28810,4138),(29120,4179),(29460,4224),(29850,4272),(30290,4330),(30510,4359),(30820,4393),(31170,4439),(31330,4462),(31510,4489),(31860,4536),(32300,4589),(32680,4641),(32730,4651),(32950,4674),(33250,4713),(33600,4756),(33990,4805),(34410,4861),(34890,4920),(35380,4990),(35850,5060),(36030,5082)]
def c964tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c964 : PaidIndex 31 964 := by
  have sub : c964bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c964bounds.Sublist Caps109u10.bounds)
  exact c964tree.paid (domain := p109.wheel) (blocks := c964bounds) (fun c h => Caps109u10.sound c (sub h)) 31 964 (by decide +kernel)
def c965bounds : List (ℕ × ℕ) := [(25540,3698),(25590,3709),(25670,3717),(25760,3729),(25880,3741),(25970,3759),(26070,3771),(26180,3787),(26340,3803),(26530,3826),(26730,3852),(26940,3883),(27140,3913),(27330,3942),(27570,3970),(27800,4005),(28090,4038),(28400,4081),(28710,4126),(29040,4170),(29410,4218),(29420,4220),(29650,4244),(29850,4272),(29860,4275),(30120,4305),(30280,4329),(30400,4344),(30730,4384),(31130,4433),(31520,4491),(31680,4513),(31860,4536),(31920,4545),(32080,4563),(32340,4594),(32390,4604),(32460,4613),(32590,4633),(32910,4668),(33250,4713),(33690,4763),(34130,4824),(34650,4889),(34800,4908)]
def c965tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c965 : PaidIndex 31 965 := by
  have sub : c965bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c965bounds.Sublist Caps109u10.bounds)
  exact c965tree.paid (domain := p109.wheel) (blocks := c965bounds) (fun c h => Caps109u10.sound c (sub h)) 31 965 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨942, c942⟩,⟨943, c943⟩,⟨944, c944⟩,⟨945, c945⟩,⟨946, c946⟩,⟨947, c947⟩,⟨948, c948⟩,⟨949, c949⟩,⟨950, c950⟩,⟨951, c951⟩,⟨952, c952⟩,⟨953, c953⟩,⟨954, c954⟩,⟨955, c955⟩,⟨956, c956⟩,⟨957, c957⟩,⟨958, c958⟩,⟨959, c959⟩,⟨960, c960⟩,⟨961, c961⟩,⟨962, c962⟩,⟨963, c963⟩,⟨964, c964⟩,⟨965, c965⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c966bounds : List (ℕ × ℕ) := [(24930,3622),(24970,3629),(25030,3634),(25120,3644),(25200,3657),(25270,3668),(25350,3679),(25440,3689),(25560,3703),(25690,3721),(25870,3739),(26020,3765),(26190,3788),(26430,3811),(26700,3846),(26950,3886),(27210,3923),(27480,3960),(27770,3999),(28140,4043),(28500,4095),(28770,4131),(28890,4148),(28950,4158),(29190,4184),(29260,4194),(29420,4220),(29720,4252),(30050,4296),(30400,4344),(30830,4395),(30840,4397),(31090,4427),(31260,4455),(31360,4463),(31590,4502),(31850,4535),(32150,4572),(32500,4615),(32890,4664),(33300,4719),(33610,4760)]
def c966tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c966 : PaidIndex 31 966 := by
  have sub : c966bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c966bounds.Sublist Caps109u10.bounds)
  exact c966tree.paid (domain := p109.wheel) (blocks := c966bounds) (fun c h => Caps109u10.sound c (sub h)) 31 966 (by decide +kernel)
def c967bounds : List (ℕ × ℕ) := [(24730,3591),(24880,3609),(24970,3629),(25120,3644),(25250,3665),(25390,3684),(25570,3705),(25770,3731),(25970,3759),(26200,3790),(26480,3822),(26810,3864),(27130,3912),(27470,3958),(27840,4008),(28270,4061),(28320,4067),(28360,4074),(28400,4081),(28440,4087),(28470,4092),(28520,4097),(28560,4103),(28600,4110),(28640,4115),(28670,4120),(28690,4123),(28750,4128),(28790,4136),(28830,4143),(28890,4148),(28940,4157),(29010,4164),(29050,4173),(29160,4180),(29280,4196),(29370,4213),(29470,4226),(29610,4240),(29780,4260),(29950,4284),(30130,4309),(30310,4334),(30510,4359),(30780,4389),(31110,4429),(31460,4477),(31800,4527),(32170,4576),(32560,4628),(32840,4664)]
def c967tree : CapTree := (.slab .leaf .leaf)
theorem c967 : PaidIndex 31 967 := by
  have sub : c967bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c967bounds.Sublist Caps109u10.bounds)
  exact c967tree.paid (domain := p109.wheel) (blocks := c967bounds) (fun c h => Caps109u10.sound c (sub h)) 31 967 (by decide +kernel)
def c968bounds : List (ℕ × ℕ) := [(23870,3476),(23940,3486),(24020,3497),(24130,3509),(24240,3523),(24390,3541),(24530,3562),(24680,3583),(24860,3604),(25020,3632),(25180,3655),(25350,3679),(25560,3703),(25780,3733),(26020,3765),(26330,3801),(26700,3846),(27070,3901),(27430,3954),(27480,3960),(27660,3986),(27810,4007),(27860,4012),(28110,4042),(28270,4061),(28390,4077),(28650,4117),(28930,4155),(29280,4196),(29390,4216),(29540,4234),(29700,4247),(29750,4256),(29970,4286),(30130,4309),(30190,4317),(30290,4330),(30450,4349),(30750,4387),(31110,4429),(31480,4481),(31850,4535),(32290,4588),(32460,4613)]
def c968tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c968 : PaidIndex 31 968 := by
  have sub : c968bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c968bounds.Sublist Caps109u10.bounds)
  exact c968tree.paid (domain := p109.wheel) (blocks := c968bounds) (fun c h => Caps109u10.sound c (sub h)) 31 968 (by decide +kernel)
def c969bounds : List (ℕ × ℕ) := [(23100,3371),(23180,3384),(23310,3397),(23430,3415),(23580,3431),(23710,3455),(23850,3474),(24010,3495),(24210,3516),(24420,3547),(24660,3578),(24900,3614),(25140,3649),(25390,3684),(25690,3721),(26020,3765),(26430,3811),(26440,3814),(26470,3820),(26500,3824),(26550,3828),(26610,3837),(26690,3845),(26750,3857),(26810,3864),(26860,3873),(26890,3880),(26950,3886),(27000,3894),(27070,3901),(27130,3912),(27200,3920),(27240,3929),(27270,3933),(27320,3941),(27390,3947),(27470,3958),(27570,3970),(27650,3984),(27750,3996),(27850,4010),(27990,4025),(28150,4045),(28320,4067),(28470,4092),(28630,4113),(28790,4136),(28950,4158),(29190,4184),(29410,4218),(29700,4247),(30000,4292),(30310,4334),(30710,4380),(31160,4438),(31350,4462)]
def c969tree : CapTree := (.slab .leaf .leaf)
theorem c969 : PaidIndex 31 969 := by
  have sub : c969bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c969bounds.Sublist Caps109u10.bounds)
  exact c969tree.paid (domain := p109.wheel) (blocks := c969bounds) (fun c h => Caps109u10.sound c (sub h)) 31 969 (by decide +kernel)
def c970bounds : List (ℕ × ℕ) := [(22320,3266),(22380,3277),(22420,3287),(22470,3293),(22510,3300),(22590,3306),(22700,3318),(22820,3333),(22920,3352),(23060,3365),(23200,3387),(23350,3406),(23570,3429),(23760,3462),(23980,3489),(24230,3521),(24490,3558),(24760,3597),(25040,3636),(25330,3677),(25680,3718),(25890,3743),(26070,3771),(26100,3776),(26370,3807),(26400,3810),(26700,3846),(27000,3894),(27280,3937),(27430,3954),(27590,3973),(27620,3978),(27750,3996),(27910,4018),(28000,4028),(28110,4042),(28270,4061),(28350,4071),(28580,4106),(28810,4138),(29050,4173),(29340,4208),(29700,4247),(30100,4301),(30280,4329)]
def c970tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c970 : PaidIndex 31 970 := by
  have sub : c970bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c970bounds.Sublist Caps109u10.bounds)
  exact c970tree.paid (domain := p109.wheel) (blocks := c970bounds) (fun c h => Caps109u10.sound c (sub h)) 31 970 (by decide +kernel)
def c971bounds : List (ℕ × ℕ) := [(21560,3165),(21600,3172),(21670,3180),(21720,3189),(21780,3195),(21870,3206),(21970,3219),(22050,3231),(22160,3246),(22270,3261),(22380,3277),(22470,3293),(22650,3308),(22820,3333),(23030,3359),(23260,3390),(23530,3424),(23760,3462),(24020,3497),(24330,3535),(24670,3582),(24850,3602),(25020,3632),(25200,3657),(25380,3682),(25390,3684),(25510,3698),(25620,3712),(25890,3743),(26160,3785),(26500,3824),(26560,3830),(26740,3855),(26860,3873),(26930,3882),(27110,3908),(27230,3927),(27270,3933),(27310,3940),(27470,3958),(27670,3988),(27900,4015),(28170,4049),(28440,4087),(28750,4128),(29050,4173),(29250,4192)]
def c971tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c971 : PaidIndex 31 971 := by
  have sub : c971bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c971bounds.Sublist Caps109u10.bounds)
  exact c971tree.paid (domain := p109.wheel) (blocks := c971bounds) (fun c h => Caps109u10.sound c (sub h)) 31 971 (by decide +kernel)
def c972bounds : List (ℕ × ℕ) := [(20820,3063),(20840,3068),(20860,3072),(20880,3074),(20960,3078),(21000,3086),(21040,3095),(21130,3100),(21220,3114),(21320,3128),(21390,3140),(21490,3153),(21560,3165),(21660,3177),(21760,3193),(21870,3206),(21990,3223),(22120,3241),(22260,3257),(22390,3280),(22510,3300),(22700,3318),(22890,3345),(23100,3371),(23340,3403),(23610,3440),(23880,3479),(23940,3486),(24090,3503),(24220,3519),(24250,3526),(24420,3547),(24580,3570),(24620,3573),(24650,3578),(24860,3604),(25050,3638),(25260,3666),(25500,3696),(25570,3705),(25670,3717),(25770,3731),(25890,3743),(26010,3763),(26070,3771),(26140,3781),(26320,3799),(26390,3810),(26530,3826),(26740,3855),(26950,3886),(27180,3917),(27410,3951),(27650,3984),(27910,4018),(28250,4057)]
def c972tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c972 : PaidIndex 31 972 := by
  have sub : c972bounds ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : c972bounds.Sublist Caps109u10.bounds)
  exact c972tree.paid (domain := p109.wheel) (blocks := c972bounds) (fun c h => Caps109u10.sound c (sub h)) 31 972 (by decide +kernel)
def c973bounds : List (ℕ × ℕ) := [(20220,2924),(20344,2942),(20484,2960),(20632,2981),(20820,3002),(21040,3030),(21292,3062),(21520,3098),(21808,3131),(22108,3173),(22452,3217),(22808,3267),(23232,3319),(23724,3381),(24288,3452),(24876,3534),(25492,3620),(26200,3710),(26980,3813),(27280,3852)]
def c973tree : CapTree := .leaf
theorem c973 : PaidIndex 31 973 := by
  have sub : c973bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c973bounds.Sublist Caps109u4.bounds)
  exact c973tree.paid (domain := p109.wheel) (blocks := c973bounds) (fun c h => Caps109u4.sound c (sub h)) 31 973 (by decide +kernel)
def c974bounds : List (ℕ × ℕ) := [(20040,2896),(20200,2921),(20356,2944),(20544,2967),(20768,2994),(21028,3027),(21304,3065),(21596,3105),(21924,3148),(22292,3196),(22680,3249),(23132,3306),(23628,3371),(24220,3444),(24860,3530),(25524,3624),(26280,3719),(26348,3728)]
def c974tree : CapTree := .leaf
theorem c974 : PaidIndex 31 974 := by
  have sub : c974bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c974bounds.Sublist Caps109u4.bounds)
  exact c974tree.paid (domain := p109.wheel) (blocks := c974bounds) (fun c h => Caps109u4.sound c (sub h)) 31 974 (by decide +kernel)
def c975bounds : List (ℕ × ℕ) := [(19536,2834),(19648,2849),(19800,2865),(19940,2888),(20104,2908),(20272,2932),(20448,2957),(20652,2982),(20888,3012),(21180,3046),(21480,3089),(21816,3133),(22180,3182),(22548,3235),(22972,3289),(23492,3351),(24052,3426),(24684,3508),(25344,3600),(26044,3692)]
def c975tree : CapTree := .leaf
theorem c975 : PaidIndex 31 975 := by
  have sub : c975bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c975bounds.Sublist Caps109u4.bounds)
  exact c975tree.paid (domain := p109.wheel) (blocks := c975bounds) (fun c h => Caps109u4.sound c (sub h)) 31 975 (by decide +kernel)
def c976bounds : List (ℕ × ℕ) := [(18860,2740),(18928,2751),(18988,2761),(19068,2769),(19192,2781),(19308,2799),(19424,2816),(19528,2833),(19644,2848),(19800,2865),(19940,2888),(20104,2908),(20272,2932),(20448,2957),(20652,2982),(20888,3012),(21180,3046),(21480,3089),(21816,3133),(22180,3182),(22548,3235),(22972,3289),(23492,3351),(24052,3426),(24684,3508),(25344,3600),(25448,3614)]
def c976tree : CapTree := .leaf
theorem c976 : PaidIndex 31 976 := by
  have sub : c976bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c976bounds.Sublist Caps109u4.bounds)
  exact c976tree.paid (domain := p109.wheel) (blocks := c976bounds) (fun c h => Caps109u4.sound c (sub h)) 31 976 (by decide +kernel)
def c977bounds : List (ℕ × ℕ) := [(18228,2654),(18300,2664),(18416,2675),(18528,2692),(18636,2708),(18760,2724),(18868,2742),(18972,2758),(19128,2772),(19280,2796),(19440,2818),(19596,2841),(19780,2864),(19956,2891),(20172,2917),(20376,2948),(20616,2978),(20916,3013),(21260,3057),(21608,3107),(21992,3158),(22432,3214),(22900,3279),(23444,3347),(24060,3427),(24580,3492)]
def c977tree : CapTree := .leaf
theorem c977 : PaidIndex 31 977 := by
  have sub : c977bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c977bounds.Sublist Caps109u4.bounds)
  exact c977tree.paid (domain := p109.wheel) (blocks := c977bounds) (fun c h => Caps109u4.sound c (sub h)) 31 977 (by decide +kernel)
def c978bounds : List (ℕ × ℕ) := [(17620,2571),(17672,2580),(17716,2588),(17768,2595),(17824,2602),(17904,2610),(18000,2622),(18108,2636),(18216,2652),(18336,2668),(18484,2685),(18632,2707),(18808,2729),(18944,2754),(19160,2774),(19356,2806),(19540,2835),(19748,2862),(19956,2891),(20208,2923),(20484,2960),(20808,3000),(21180,3046),(21560,3102),(21992,3158),(22476,3221),(22988,3292),(23604,3367),(23740,3382)]
def c978tree : CapTree := .leaf
theorem c978 : PaidIndex 31 978 := by
  have sub : c978bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c978bounds.Sublist Caps109u4.bounds)
  exact c978tree.paid (domain := p109.wheel) (blocks := c978bounds) (fun c h => Caps109u4.sound c (sub h)) 31 978 (by decide +kernel)
def c979bounds : List (ℕ × ℕ) := [(17260,2523),(17576,2565),(17912,2612),(18284,2662),(18704,2718),(19188,2780),(19596,2841),(19672,2852),(19848,2872),(20064,2900),(20108,2909),(20372,2947),(20700,2986),(21068,3034),(21468,3088),(21916,3147),(22420,3212),(22928,3286)]
def c979tree : CapTree := (.slab .leaf .leaf)
theorem c979 : PaidIndex 31 979 := by
  have sub : c979bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c979bounds.Sublist Caps109u4.bounds)
  exact c979tree.paid (domain := p109.wheel) (blocks := c979bounds) (fun c h => Caps109u4.sound c (sub h)) 31 979 (by decide +kernel)
def c980bounds : List (ℕ × ℕ) := [(16632,2442),(16888,2476),(17208,2515),(17532,2562),(17904,2610),(18328,2666),(18808,2729),(18928,2751),(19184,2778),(19324,2800),(19388,2810),(19428,2817),(19688,2853),(19956,2891),(20256,2930),(20584,2974),(20968,3022),(21404,3079),(21888,3143),(22144,3177)]
def c980tree : CapTree := (.slab .leaf .leaf)
theorem c980 : PaidIndex 31 980 := by
  have sub : c980bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c980bounds.Sublist Caps109u4.bounds)
  exact c980tree.paid (domain := p109.wheel) (blocks := c980bounds) (fun c h => Caps109u4.sound c (sub h)) 31 980 (by decide +kernel)
def c981bounds : List (ℕ × ℕ) := [(16084,2368),(16348,2401),(16620,2440),(16920,2481),(17276,2525),(17668,2579),(18112,2637),(18300,2664),(18536,2693),(18604,2703),(18736,2720),(18804,2728),(19060,2768),(19352,2805),(19644,2848),(19956,2891),(20304,2937),(20724,2988),(21196,3050),(21388,3076)]
def c981tree : CapTree := (.slab .leaf .leaf)
theorem c981 : PaidIndex 31 981 := by
  have sub : c981bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c981bounds.Sublist Caps109u4.bounds)
  exact c981tree.paid (domain := p109.wheel) (blocks := c981bounds) (fun c h => Caps109u4.sound c (sub h)) 31 981 (by decide +kernel)
def c982bounds : List (ℕ × ℕ) := [(15552,2293),(15780,2325),(16036,2360),(16312,2398),(16616,2439),(16952,2485),(17348,2535),(17668,2579),(17764,2594),(17848,2605),(18072,2632),(18104,2635),(18316,2665),(18588,2701),(18864,2741),(19200,2782),(19504,2831),(19880,2876),(20272,2932),(20660,2984)]
def c982tree : CapTree := (.slab .leaf .leaf)
theorem c982 : PaidIndex 31 982 := by
  have sub : c982bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c982bounds.Sublist Caps109u4.bounds)
  exact c982tree.paid (domain := p109.wheel) (blocks := c982bounds) (fun c h => Caps109u4.sound c (sub h)) 31 982 (by decide +kernel)
def c983bounds : List (ℕ × ℕ) := [(15012,2226),(15244,2254),(15516,2288),(15796,2329),(16104,2370),(16456,2418),(16860,2470),(17080,2502),(17296,2528),(17316,2531),(17496,2555),(17524,2560),(17764,2594),(18064,2630),(18384,2674),(18752,2722),(19168,2776),(19568,2838),(19952,2890)]
def c983tree : CapTree := (.slab .leaf .leaf)
theorem c983 : PaidIndex 31 983 := by
  have sub : c983bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c983bounds.Sublist Caps109u4.bounds)
  exact c983tree.paid (domain := p109.wheel) (blocks := c983bounds) (fun c h => Caps109u4.sound c (sub h)) 31 983 (by decide +kernel)
def c984bounds : List (ℕ × ℕ) := [(14496,2153),(14688,2178),(14880,2206),(15068,2235),(15320,2264),(15588,2301),(15888,2342),(16224,2387),(16472,2419),(16604,2437),(16620,2440),(16788,2462),(16904,2479),(16968,2487),(17196,2514),(17436,2547),(17692,2583),(17992,2621),(18316,2665),(18660,2713),(19008,2763),(19272,2793)]
def c984tree : CapTree := (.slab .leaf .leaf)
theorem c984 : PaidIndex 31 984 := by
  have sub : c984bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c984bounds.Sublist Caps109u4.bounds)
  exact c984tree.paid (domain := p109.wheel) (blocks := c984bounds) (fun c h => Caps109u4.sound c (sub h)) 31 984 (by decide +kernel)
def c985bounds : List (ℕ × ℕ) := [(14016,2084),(14196,2108),(14388,2135),(14572,2164),(14784,2190),(15000,2223),(15264,2256),(15560,2295),(15880,2340),(15884,2341),(16000,2356),(16140,2373),(16228,2388),(16268,2394),(16336,2401),(16432,2413),(16604,2437),(16788,2462),(16980,2490),(17232,2518),(17500,2556),(17768,2595),(18104,2635),(18484,2685),(18612,2704)]
def c985tree : CapTree := (.slab .leaf .leaf)
theorem c985 : PaidIndex 31 985 := by
  have sub : c985bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c985bounds.Sublist Caps109u4.bounds)
  exact c985tree.paid (domain := p109.wheel) (blocks := c985bounds) (fun c h => Caps109u4.sound c (sub h)) 31 985 (by decide +kernel)
def c986bounds : List (ℕ × ℕ) := [(13584,2023),(13768,2051),(13980,2079),(14220,2111),(14460,2146),(14724,2183),(15000,2223),(15328,2265),(15380,2271),(15524,2290),(15688,2311),(15708,2314),(15784,2327),(15848,2336),(16032,2359),(16224,2387),(16440,2414),(16672,2448),(16924,2482),(17240,2520),(17584,2567),(17964,2617),(17976,2620)]
def c986tree : CapTree := (.slab .leaf .leaf)
theorem c986 : PaidIndex 31 986 := by
  have sub : c986bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c986bounds.Sublist Caps109u4.bounds)
  exact c986tree.paid (domain := p109.wheel) (blocks := c986bounds) (fun c h => Caps109u4.sound c (sub h)) 31 986 (by decide +kernel)
def c987bounds : List (ℕ × ℕ) := [(13080,1955),(13200,1975),(13356,1994),(13536,2017),(13712,2044),(13924,2071),(14168,2103),(14424,2140),(14688,2178),(14804,2195),(14872,2205),(14936,2215),(14948,2218),(15004,2224),(15068,2235),(15168,2244),(15252,2255),(15276,2259),(15404,2275),(15556,2294),(15720,2316),(15884,2341),(16060,2366),(16260,2392),(16500,2422),(16764,2457),(17040,2496),(17364,2537)]
def c987tree : CapTree := (.slab .leaf .leaf)
theorem c987 : PaidIndex 31 987 := by
  have sub : c987bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c987bounds.Sublist Caps109u4.bounds)
  exact c987tree.paid (domain := p109.wheel) (blocks := c987bounds) (fun c h => Caps109u4.sound c (sub h)) 31 987 (by decide +kernel)
def c988bounds : List (ℕ × ℕ) := [(12780,1915),(12924,1933),(13072,1954),(13216,1977),(13380,1998),(13584,2023),(13792,2054),(14024,2086),(14304,2121),(14468,2148),(14536,2158),(14568,2163),(14596,2168),(14684,2177),(14740,2186),(14784,2190),(14872,2205),(14948,2218),(15040,2229),(15156,2243),(15280,2260),(15444,2279),(15608,2303),(15792,2328),(15988,2355),(16204,2384),(16448,2417),(16708,2453),(16768,2458)]
def c988tree : CapTree := (.slab .leaf .leaf)
theorem c988 : PaidIndex 31 988 := by
  have sub : c988bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c988bounds.Sublist Caps109u4.bounds)
  exact c988tree.paid (domain := p109.wheel) (blocks := c988bounds) (fun c h => Caps109u4.sound c (sub h)) 31 988 (by decide +kernel)
def c989bounds : List (ℕ × ℕ) := [(12620,1894),(12740,1907),(12868,1927),(13012,1946),(13164,1968),(13344,1991),(13540,2018),(13744,2048),(13972,2078),(14228,2113),(14320,2124),(14396,2136),(14404,2137),(14460,2146),(14520,2156),(14580,2165),(14672,2174),(14772,2188),(14860,2203),(14940,2216),(15028,2228),(15148,2241),(15276,2259),(15428,2278),(15588,2301),(15780,2325),(15972,2353),(16200,2382),(16384,2406)]
def c989tree : CapTree := (.slab .leaf .leaf)
theorem c989 : PaidIndex 31 989 := by
  have sub : c989bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c989bounds.Sublist Caps109u4.bounds)
  exact c989tree.paid (domain := p109.wheel) (blocks := c989bounds) (fun c h => Caps109u4.sound c (sub h)) 31 989 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨966, c966⟩,⟨967, c967⟩,⟨968, c968⟩,⟨969, c969⟩,⟨970, c970⟩,⟨971, c971⟩,⟨972, c972⟩,⟨973, c973⟩,⟨974, c974⟩,⟨975, c975⟩,⟨976, c976⟩,⟨977, c977⟩,⟨978, c978⟩,⟨979, c979⟩,⟨980, c980⟩,⟨981, c981⟩,⟨982, c982⟩,⟨983, c983⟩,⟨984, c984⟩,⟨985, c985⟩,⟨986, c986⟩,⟨987, c987⟩,⟨988, c988⟩,⟨989, c989⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c990bounds : List (ℕ × ℕ) := [(12248,1838),(12364,1859),(12500,1877),(12660,1897),(12828,1922),(13020,1947),(13200,1975),(13424,2004),(13684,2038),(13844,2060),(13944,2072),(13968,2077),(14028,2087),(14124,2100),(14236,2114),(14244,2116),(14364,2130),(14476,2150),(14592,2167),(14732,2184),(14872,2205),(15012,2226),(15192,2246),(15400,2274),(15628,2305),(15876,2339),(16172,2377),(16196,2381)]
def c990tree : CapTree := (.slab .leaf .leaf)
theorem c990 : PaidIndex 31 990 := by
  have sub : c990bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c990bounds.Sublist Caps109u4.bounds)
  exact c990tree.paid (domain := p109.wheel) (blocks := c990bounds) (fun c h => Caps109u4.sound c (sub h)) 31 990 (by decide +kernel)
def c991bounds : List (ℕ × ℕ) := [(11768,1780),(11888,1790),(12020,1808),(12184,1828),(12336,1853),(12492,1876),(12672,1900),(12868,1927),(13088,1957),(13344,1991),(13356,1994),(13408,2003),(13484,2011),(13580,2022),(13624,2030),(13680,2037),(13764,2051),(13780,2052),(13896,2067),(14016,2084),(14152,2102),(14312,2123),(14460,2146),(14604,2169),(14784,2190),(14944,2217),(15148,2241),(15384,2272),(15644,2307)]
def c991tree : CapTree := (.slab .leaf .leaf)
theorem c991 : PaidIndex 31 991 := by
  have sub : c991bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c991bounds.Sublist Caps109u4.bounds)
  exact c991tree.paid (domain := p109.wheel) (blocks := c991bounds) (fun c h => Caps109u4.sound c (sub h)) 31 991 (by decide +kernel)
def c992bounds : List (ℕ × ℕ) := [(11424,1728),(11536,1744),(11648,1761),(11760,1777),(11928,1796),(12104,1821),(12300,1848),(12504,1878),(12744,1909),(12940,1935),(13012,1946),(13024,1948),(13116,1961),(13200,1975),(13300,1984),(13324,1988),(13440,2005),(13584,2023),(13716,2045),(13876,2065),(14044,2089),(14240,2115),(14440,2143),(14672,2174),(14896,2209),(15108,2238)]
def c992tree : CapTree := (.slab .leaf .leaf)
theorem c992 : PaidIndex 31 992 := by
  have sub : c992bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c992bounds.Sublist Caps109u4.bounds)
  exact c992tree.paid (domain := p109.wheel) (blocks := c992bounds) (fun c h => Caps109u4.sound c (sub h)) 31 992 (by decide +kernel)
def c993bounds : List (ℕ × ℕ) := [(11008,1670),(11084,1681),(11140,1692),(11228,1701),(11308,1714),(11416,1727),(11528,1743),(11640,1759),(11760,1777),(11928,1796),(12104,1821),(12300,1848),(12452,1869),(12488,1875),(12504,1878),(12516,1880),(12560,1885),(12608,1891),(12660,1897),(12708,1906),(12744,1909),(12764,1913),(12828,1922),(12852,1924),(12912,1932),(12992,1944),(13080,1955),(13172,1969),(13292,1983),(13400,2001),(13540,2018),(13684,2038),(13844,2060),(14020,2085),(14220,2111),(14428,2141),(14592,2167)]
def c993tree : CapTree := (.slab .leaf .leaf)
theorem c993 : PaidIndex 31 993 := by
  have sub : c993bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c993bounds.Sublist Caps109u4.bounds)
  exact c993tree.paid (domain := p109.wheel) (blocks := c993bounds) (fun c h => Caps109u4.sound c (sub h)) 31 993 (by decide +kernel)
def c994bounds : List (ℕ × ℕ) := [(10672,1619),(10764,1635),(10852,1650),(10964,1663),(11076,1680),(11196,1697),(11340,1716),(11484,1738),(11640,1759),(11820,1784),(12048,1810),(12056,1813),(12108,1822),(12192,1830),(12268,1842),(12292,1845),(12340,1854),(12416,1865),(12420,1865),(12500,1877),(12600,1889),(12696,1904),(12816,1919),(12948,1937),(13088,1957),(13232,1978),(13384,2000),(13584,2023),(13788,2053),(14016,2084),(14096,2096)]
def c994tree : CapTree := (.slab .leaf .leaf)
theorem c994 : PaidIndex 31 994 := by
  have sub : c994bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c994bounds.Sublist Caps109u4.bounds)
  exact c994tree.paid (domain := p109.wheel) (blocks := c994bounds) (fun c h => Caps109u4.sound c (sub h)) 31 994 (by decide +kernel)
def c995bounds : List (ℕ × ℕ) := [(10328,1572),(10432,1588),(10568,1604),(10700,1625),(10836,1645),(10980,1666),(11120,1688),(11288,1710),(11464,1736),(11632,1758),(11684,1763),(11688,1764),(11728,1772),(11760,1777),(11812,1783),(11900,1791),(11928,1796),(11980,1804),(12000,1806),(12080,1817),(12200,1832),(12324,1850),(12452,1869),(12572,1888),(12708,1906),(12868,1927),(13036,1951),(13216,1977),(13424,2004),(13612,2028)]
def c995tree : CapTree := (.slab .leaf .leaf)
theorem c995 : PaidIndex 31 995 := by
  have sub : c995bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c995bounds.Sublist Caps109u4.bounds)
  exact c995tree.paid (domain := p109.wheel) (blocks := c995bounds) (fun c h => Caps109u4.sound c (sub h)) 31 995 (by decide +kernel)
def c996bounds : List (ℕ × ℕ) := [(10176,1554),(10272,1565),(10372,1579),(10476,1595),(10612,1611),(10740,1632),(10860,1651),(11008,1670),(11160,1693),(11340,1716),(11484,1738),(11512,1741),(11536,1744),(11556,1746),(11584,1752),(11596,1753),(11620,1757),(11676,1762),(11720,1770),(11760,1777),(11812,1783),(11900,1791),(11980,1804),(12080,1817),(12200,1832),(12324,1850),(12452,1869),(12572,1888),(12708,1906),(12868,1927),(13036,1951),(13148,1965)]
def c996tree : CapTree := (.slab .leaf .leaf)
theorem c996 : PaidIndex 31 996 := by
  have sub : c996bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c996bounds.Sublist Caps109u4.bounds)
  exact c996tree.paid (domain := p109.wheel) (blocks := c996bounds) (fun c h => Caps109u4.sound c (sub h)) 31 996 (by decide +kernel)
def c997bounds : List (ℕ × ℕ) := [(9964,1523),(10052,1535),(10132,1549),(10232,1561),(10356,1576),(10476,1595),(10628,1614),(10772,1637),(10932,1660),(11100,1684),(11232,1702),(11260,1706),(11288,1710),(11296,1711),(11340,1716),(11380,1723),(11424,1728),(11464,1736),(11524,1742),(11580,1750),(11640,1759),(11708,1768),(11764,1779),(11844,1787),(11940,1799),(12064,1814),(12208,1833),(12348,1855),(12492,1876),(12660,1897),(12844,1923),(12996,1945)]
def c997tree : CapTree := (.slab .leaf .leaf)
theorem c997 : PaidIndex 31 997 := by
  have sub : c997bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c997bounds.Sublist Caps109u4.bounds)
  exact c997tree.paid (domain := p109.wheel) (blocks := c997bounds) (fun c h => Caps109u4.sound c (sub h)) 31 997 (by decide +kernel)
def c998bounds : List (ℕ × ℕ) := [(9636,1476),(9732,1488),(9820,1503),(9944,1517),(10056,1536),(10168,1553),(10324,1571),(10476,1595),(10664,1618),(10840,1647),(10848,1649),(10884,1652),(10912,1658),(10960,1662),(11000,1669),(11052,1674),(11060,1676),(11104,1685),(11136,1690),(11188,1696),(11204,1699),(11244,1704),(11304,1713),(11376,1722),(11452,1733),(11536,1744),(11620,1757),(11720,1770),(11820,1784),(11944,1801),(12088,1819),(12264,1841),(12448,1868),(12628,1896),(12700,1905)]
def c998tree : CapTree := (.slab .leaf .leaf)
theorem c998 : PaidIndex 31 998 := by
  have sub : c998bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c998bounds.Sublist Caps109u4.bounds)
  exact c998tree.paid (domain := p109.wheel) (blocks := c998bounds) (fun c h => Caps109u4.sound c (sub h)) 31 998 (by decide +kernel)
def c999bounds : List (ℕ × ℕ) := [(9320,1434),(9408,1446),(9508,1460),(9636,1476),(9768,1494),(9940,1516),(10092,1543),(10276,1566),(10476,1595),(10532,1601),(10616,1612),(10700,1625),(10712,1626),(10776,1638),(10828,1644),(10848,1649),(10932,1660),(11044,1673),(11136,1690),(11244,1704),(11372,1721),(11508,1740),(11648,1761),(11812,1783),(12020,1808),(12256,1840),(12264,1841)]
def c999tree : CapTree := (.slab .leaf .leaf)
theorem c999 : PaidIndex 31 999 := by
  have sub : c999bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c999bounds.Sublist Caps109u4.bounds)
  exact c999tree.paid (domain := p109.wheel) (blocks := c999bounds) (fun c h => Caps109u4.sound c (sub h)) 31 999 (by decide +kernel)
def c1000bounds : List (ℕ × ℕ) := [(8976,1387),(9032,1395),(9088,1403),(9156,1412),(9244,1423),(9328,1436),(9424,1449),(9532,1464),(9688,1481),(9848,1505),(10000,1530),(10132,1549),(10152,1551),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10380,1581),(10420,1585),(10460,1593),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11452,1733),(11608,1755),(11764,1779),(11848,1788)]
def c1000tree : CapTree := (.slab .leaf .leaf)
theorem c1000 : PaidIndex 31 1000 := by
  have sub : c1000bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1000bounds.Sublist Caps109u4.bounds)
  exact c1000tree.paid (domain := p109.wheel) (blocks := c1000bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1000 (by decide +kernel)
def c1001bounds : List (ℕ × ℕ) := [(8724,1347),(8820,1360),(8912,1376),(8992,1391),(9088,1403),(9212,1418),(9332,1437),(9480,1456),(9664,1479),(9820,1503),(9880,1508),(9900,1511),(9964,1523),(10016,1533),(10080,1540),(10084,1542),(10108,1546),(10152,1551),(10236,1562),(10352,1575),(10460,1593),(10596,1610),(10732,1631),(10860,1651),(11032,1671),(11200,1698),(11392,1724),(11440,1732)]
def c1001tree : CapTree := (.slab .leaf .leaf)
theorem c1001 : PaidIndex 31 1001 := by
  have sub : c1001bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1001bounds.Sublist Caps109u4.bounds)
  exact c1001tree.paid (domain := p109.wheel) (blocks := c1001bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1001 (by decide +kernel)
def c1002bounds : List (ℕ × ℕ) := [(8404,1304),(8480,1313),(8560,1325),(8664,1337),(8760,1353),(8860,1368),(8964,1384),(9072,1400),(9204,1417),(9336,1438),(9456,1454),(9484,1457),(9492,1458),(9520,1461),(9552,1466),(9592,1471),(9644,1478),(9700,1483),(9716,1486),(9768,1494),(9784,1497),(9868,1507),(9952,1519),(10016,1533),(10092,1543),(10176,1554),(10296,1568),(10424,1586),(10576,1606),(10720,1629),(10860,1651),(11044,1673),(11052,1674)]
def c1002tree : CapTree := (.slab .leaf .leaf)
theorem c1002 : PaidIndex 31 1002 := by
  have sub : c1002bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1002bounds.Sublist Caps109u4.bounds)
  exact c1002tree.paid (domain := p109.wheel) (blocks := c1002bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1002 (by decide +kernel)
def c1003bounds : List (ℕ × ℕ) := [(8120,1264),(8184,1272),(8240,1282),(8320,1291),(8400,1302),(8496,1316),(8616,1331),(8744,1350),(8868,1370),(8984,1389),(9124,1407),(9132,1409),(9144,1411),(9160,1413),(9168,1415),(9196,1416),(9240,1421),(9264,1427),(9280,1429),(9288,1430),(9324,1435),(9352,1440),(9404,1445),(9440,1452),(9452,1453),(9508,1460),(9580,1469),(9684,1480),(9780,1496),(9900,1511),(9988,1529),(10092,1543),(10220,1559),(10372,1579),(10548,1602),(10672,1619)]
def c1003tree : CapTree := (.slab .leaf .leaf)
theorem c1003 : PaidIndex 31 1003 := by
  have sub : c1003bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1003bounds.Sublist Caps109u4.bounds)
  exact c1003tree.paid (domain := p109.wheel) (blocks := c1003bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1003 (by decide +kernel)
def c1004bounds : List (ℕ × ℕ) := [(7872,1226),(7948,1237),(8024,1249),(8100,1261),(8188,1273),(8272,1287),(8384,1300),(8512,1318),(8668,1338),(8824,1362),(8852,1366),(8896,1372),(8932,1379),(8964,1384),(8976,1387),(8984,1389),(9000,1392),(9032,1395),(9072,1400),(9120,1406),(9160,1413),(9224,1420),(9288,1430),(9352,1440),(9424,1449),(9520,1461),(9636,1476),(9768,1494),(9920,1514),(10064,1538),(10228,1560),(10308,1570)]
def c1004tree : CapTree := (.slab .leaf .leaf)
theorem c1004 : PaidIndex 31 1004 := by
  have sub : c1004bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1004bounds.Sublist Caps109u4.bounds)
  exact c1004tree.paid (domain := p109.wheel) (blocks := c1004bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1004 (by decide +kernel)
def c1005bounds : List (ℕ × ℕ) := [(7600,1186),(7656,1195),(7712,1204),(7780,1213),(7856,1223),(7940,1235),(8020,1247),(8100,1261),(8192,1274),(8288,1288),(8400,1302),(8528,1320),(8532,1321),(8536,1322),(8540,1323),(8544,1324),(8560,1325),(8592,1327),(8620,1332),(8664,1337),(8692,1342),(8700,1343),(8732,1349),(8760,1353),(8800,1358),(8816,1360),(8832,1364),(8864,1369),(8904,1374),(8948,1381),(8976,1387),(9000,1392),(9032,1395),(9072,1400),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9452,1453),(9552,1466),(9688,1481),(9816,1502),(9956,1521)]
def c1005tree : CapTree := (.slab .leaf .leaf)
theorem c1005 : PaidIndex 31 1005 := by
  have sub : c1005bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1005bounds.Sublist Caps109u4.bounds)
  exact c1005tree.paid (domain := p109.wheel) (blocks := c1005bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1005 (by decide +kernel)
def c1006bounds : List (ℕ × ℕ) := [(7312,1150),(7324,1153),(7336,1155),(7348,1157),(7360,1159),(7392,1161),(7428,1166),(7492,1172),(7576,1182),(7656,1195),(7728,1207),(7832,1219),(7944,1236),(8048,1253),(8172,1270),(8300,1289),(8384,1300),(8448,1309),(8480,1313),(8516,1319),(8600,1328),(8724,1347),(8820,1360),(8856,1367),(8896,1372),(8964,1384),(8976,1387),(9032,1395),(9052,1397),(9100,1405),(9196,1416),(9288,1430),(9404,1445),(9528,1463),(9616,1475)]
def c1006tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1006 : PaidIndex 31 1006 := by
  have sub : c1006bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1006bounds.Sublist Caps109u4.bounds)
  exact c1006tree.paid (domain := p109.wheel) (blocks := c1006bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1006 (by decide +kernel)
def c1007bounds : List (ℕ × ℕ) := [(7088,1117),(7124,1123),(7168,1129),(7208,1136),(7260,1142),(7312,1150),(7352,1158),(7416,1165),(7504,1175),(7620,1189),(7728,1207),(7860,1224),(7984,1242),(7996,1245),(8020,1247),(8048,1253),(8076,1257),(8104,1262),(8132,1266),(8140,1267),(8172,1270),(8208,1277),(8232,1280),(8240,1282),(8272,1287),(8324,1292),(8384,1300),(8452,1310),(8528,1320),(8620,1332),(8724,1347),(8828,1363),(8932,1379),(9032,1395),(9144,1411),(9280,1429),(9288,1430)]
def c1007tree : CapTree := (.slab .leaf .leaf)
theorem c1007 : PaidIndex 31 1007 := by
  have sub : c1007bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1007bounds.Sublist Caps109u4.bounds)
  exact c1007tree.paid (domain := p109.wheel) (blocks := c1007bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1007 (by decide +kernel)
def c1008bounds : List (ℕ × ℕ) := [(6864,1082),(6908,1090),(6960,1097),(7012,1106),(7076,1114),(7132,1124),(7200,1133),(7264,1143),(7332,1154),(7416,1165),(7516,1177),(7652,1194),(7712,1204),(7728,1207),(7776,1211),(7800,1215),(7828,1218),(7872,1226),(7920,1232),(7952,1238),(7972,1241),(8024,1249),(8076,1257),(8124,1265),(8188,1273),(8248,1283),(8324,1292),(8404,1304),(8496,1316),(8616,1331),(8744,1350),(8868,1370),(8972,1387)]
def c1008tree : CapTree := (.slab .leaf .leaf)
theorem c1008 : PaidIndex 31 1008 := by
  have sub : c1008bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1008bounds.Sublist Caps109u4.bounds)
  exact c1008tree.paid (domain := p109.wheel) (blocks := c1008bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1008 (by decide +kernel)
def c1009bounds : List (ℕ × ℕ) := [(6628,1049),(6668,1055),(6724,1061),(6780,1070),(6844,1079),(6908,1090),(6980,1100),(7056,1111),(7124,1123),(7200,1133),(7284,1146),(7364,1160),(7492,1172),(7500,1173),(7600,1186),(7648,1193),(7684,1200),(7700,1201),(7804,1217),(7924,1234),(7948,1237),(8020,1247),(8048,1253),(8080,1259),(8144,1268),(8160,1270),(8224,1279),(8320,1291),(8412,1306),(8532,1321),(8664,1337)]
def c1009tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1009 : PaidIndex 31 1009 := by
  have sub : c1009bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1009bounds.Sublist Caps109u4.bounds)
  exact c1009tree.paid (domain := p109.wheel) (blocks := c1009bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1009 (by decide +kernel)
def c1010bounds : List (ℕ × ℕ) := [(6480,1026),(6516,1031),(6556,1037),(6584,1044),(6624,1048),(6668,1055),(6724,1061),(6780,1070),(6852,1080),(6916,1091),(6984,1101),(7060,1112),(7132,1124),(7208,1136),(7300,1148),(7332,1154),(7360,1159),(7404,1163),(7412,1164),(7428,1166),(7492,1172),(7596,1185),(7700,1201),(7760,1209),(7828,1218),(7832,1219),(7884,1228),(7896,1229),(7968,1240),(8040,1251),(8116,1263),(8196,1275),(8272,1287),(8368,1298)]
def c1010tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1010 : PaidIndex 31 1010 := by
  have sub : c1010bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1010bounds.Sublist Caps109u4.bounds)
  exact c1010tree.paid (domain := p109.wheel) (blocks := c1010bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1010 (by decide +kernel)
def c1011bounds : List (ℕ × ℕ) := [(6420,1018),(6480,1026),(6552,1036),(6612,1047),(6680,1057),(6752,1067),(6844,1079),(6936,1093),(7028,1108),(7124,1123),(7232,1138),(7260,1142),(7300,1148),(7352,1158),(7460,1167),(7592,1184),(7692,1200),(7704,1202),(7776,1211),(7864,1225),(7960,1239),(8052,1254),(8152,1269),(8176,1271)]
def c1011tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1011 : PaidIndex 31 1011 := by
  have sub : c1011bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1011bounds.Sublist Caps109u4.bounds)
  exact c1011tree.paid (domain := p109.wheel) (blocks := c1011bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1011 (by decide +kernel)
def c1012bounds : List (ℕ × ℕ) := [(6192,985),(6224,990),(6268,995),(6300,1001),(6348,1007),(6408,1015),(6472,1025),(6540,1034),(6604,1046),(6676,1056),(6752,1067),(6852,1080),(6948,1096),(6984,1101),(7036,1109),(7056,1111),(7088,1117),(7144,1125),(7156,1128),(7176,1130),(7200,1133),(7264,1143),(7324,1153),(7364,1160),(7392,1161),(7404,1163),(7428,1166),(7488,1171),(7512,1176),(7572,1181),(7616,1189),(7652,1194),(7728,1207),(7832,1219),(7940,1235),(8040,1251),(8084,1261)]
def c1012tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1012 : PaidIndex 31 1012 := by
  have sub : c1012bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1012bounds.Sublist Caps109u4.bounds)
  exact c1012tree.paid (domain := p109.wheel) (blocks := c1012bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1012 (by decide +kernel)
def c1013bounds : List (ℕ × ℕ) := [(6008,957),(6052,966),(6104,973),(6172,982),(6256,993),(6336,1006),(6424,1019),(6520,1033),(6628,1049),(6724,1061),(6748,1066),(6780,1070),(6808,1075),(6852,1080),(6876,1084),(6888,1087),(6928,1092),(6936,1093),(6976,1099),(7012,1106),(7060,1112),(7108,1120),(7152,1127),(7200,1133),(7260,1142),(7320,1151),(7392,1161),(7492,1172),(7608,1188),(7728,1207),(7808,1218)]
def c1013tree : CapTree := (.slab .leaf .leaf)
theorem c1013 : PaidIndex 31 1013 := by
  have sub : c1013bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1013bounds.Sublist Caps109u4.bounds)
  exact c1013tree.paid (domain := p109.wheel) (blocks := c1013bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1013 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨990, c990⟩,⟨991, c991⟩,⟨992, c992⟩,⟨993, c993⟩,⟨994, c994⟩,⟨995, c995⟩,⟨996, c996⟩,⟨997, c997⟩,⟨998, c998⟩,⟨999, c999⟩,⟨1000, c1000⟩,⟨1001, c1001⟩,⟨1002, c1002⟩,⟨1003, c1003⟩,⟨1004, c1004⟩,⟨1005, c1005⟩,⟨1006, c1006⟩,⟨1007, c1007⟩,⟨1008, c1008⟩,⟨1009, c1009⟩,⟨1010, c1010⟩,⟨1011, c1011⟩,⟨1012, c1012⟩,⟨1013, c1013⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1014bounds : List (ℕ × ℕ) := [(5808,927),(5856,935),(5916,943),(5988,952),(6044,964),(6104,973),(6180,983),(6268,995),(6360,1009),(6468,1024),(6484,1028),(6500,1029),(6516,1031),(6540,1034),(6556,1037),(6568,1041),(6580,1043),(6588,1045),(6604,1046),(6628,1049),(6644,1052),(6668,1055),(6680,1057),(6692,1059),(6700,1061),(6724,1061),(6760,1068),(6792,1073),(6832,1078),(6876,1084),(6928,1092),(6980,1100),(7028,1108),(7084,1116),(7144,1125),(7200,1133),(7264,1143),(7324,1153),(7404,1163),(7512,1176),(7540,1181)]
def c1014tree : CapTree := (.slab .leaf .leaf)
theorem c1014 : PaidIndex 31 1014 := by
  have sub : c1014bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1014bounds.Sublist Caps109u4.bounds)
  exact c1014tree.paid (domain := p109.wheel) (blocks := c1014bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1014 (by decide +kernel)
def c1015bounds : List (ℕ × ℕ) := [(5592,896),(5616,901),(5652,905),(5688,910),(5736,916),(5784,924),(5828,932),(5880,938),(5952,947),(6020,959),(6096,970),(6172,982),(6264,994),(6292,1000),(6336,1006),(6360,1009),(6396,1013),(6452,1023),(6468,1024),(6476,1026),(6516,1031),(6576,1042),(6644,1052),(6648,1053),(6676,1056),(6696,1060),(6736,1063),(6740,1064),(6780,1070),(6820,1077),(6868,1083),(6872,1083),(6928,1092),(6980,1100),(7036,1109),(7096,1118),(7152,1127),(7208,1136),(7268,1145),(7284,1146)]
def c1015tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1015 : PaidIndex 31 1015 := by
  have sub : c1015bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1015bounds.Sublist Caps109u4.bounds)
  exact c1015tree.paid (domain := p109.wheel) (blocks := c1015bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1015 (by decide +kernel)
def c1016bounds : List (ℕ × ℕ) := [(5396,873),(5420,876),(5444,879),(5484,883),(5532,889),(5600,898),(5684,909),(5764,922),(5856,935),(5964,949),(6060,967),(6096,970),(6120,975),(6144,979),(6180,983),(6220,989),(6256,993),(6268,995),(6312,1003),(6368,1010),(6424,1019),(6484,1028),(6556,1037),(6628,1049),(6724,1061),(6812,1076),(6908,1090),(7008,1105),(7032,1109)]
def c1016tree : CapTree := (.slab .leaf .leaf)
theorem c1016 : PaidIndex 31 1016 := by
  have sub : c1016bounds ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : c1016bounds.Sublist Caps109u4.bounds)
  exact c1016tree.paid (domain := p109.wheel) (blocks := c1016bounds) (fun c h => Caps109u4.sound c (sub h)) 31 1016 (by decide +kernel)
def c1017bounds : List (ℕ × ℕ) := [(5286,846),(5370,860),(5472,873),(5616,889),(5762,913),(5944,937),(6040,953),(6045,954),(6172,969),(6308,990),(6456,1012),(6602,1035),(6756,1059),(6792,1063)]
def c1017tree : CapTree := (.slab .leaf .leaf)
theorem c1017 : PaidIndex 31 1017 := by
  have sub : c1017bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1017bounds.Sublist Caps109u1.bounds)
  exact c1017tree.paid (domain := p109.wheel) (blocks := c1017bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1017 (by decide +kernel)
def c1018bounds : List (ℕ × ℕ) := [(5238,838),(5328,853),(5446,868),(5600,887),(5756,912),(5841,925),(5876,928),(5976,944),(6092,960),(6246,979),(6410,1004),(6560,1029)]
def c1018tree : CapTree := (.slab .leaf .leaf)
theorem c1018 : PaidIndex 31 1018 := by
  have sub : c1018bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1018bounds.Sublist Caps109u1.bounds)
  exact c1018tree.paid (domain := p109.wheel) (blocks := c1018bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1018 (by decide +kernel)
def c1019bounds : List (ℕ × ℕ) := [(5118,820),(5222,835),(5324,852),(5446,868),(5612,888),(5732,908),(5766,915),(5775,917),(5810,922),(5910,934),(6020,950),(6152,968),(6300,989),(6470,1013),(6484,1019)]
def c1019tree : CapTree := (.slab .leaf .leaf)
theorem c1019 : PaidIndex 31 1019 := by
  have sub : c1019bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1019bounds.Sublist Caps109u1.bounds)
  exact c1019tree.paid (domain := p109.wheel) (blocks := c1019bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1019 (by decide +kernel)
def c1020bounds : List (ℕ × ℕ) := [(4946,795),(5032,809),(5130,823),(5250,839),(5364,857),(5532,877),(5544,879),(5644,894),(5646,894),(5738,910),(5856,925),(5976,944),(6114,964),(6278,986),(6336,994)]
def c1020tree : CapTree := (.slab .leaf .leaf)
theorem c1020 : PaidIndex 31 1020 := by
  have sub : c1020bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1020bounds.Sublist Caps109u1.bounds)
  exact c1020tree.paid (domain := p109.wheel) (blocks := c1020bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1020 (by decide +kernel)
def c1021bounds : List (ℕ × ℕ) := [(4746,768),(4802,776),(4878,785),(4958,798),(5042,811),(5138,825),(5258,840),(5310,850),(5352,856),(5370,860),(5402,863),(5454,870),(5466,871),(5558,882),(5664,896),(5762,913),(5880,929),(6006,948),(6119,965)]
def c1021tree : CapTree := (.slab .leaf .leaf)
theorem c1021 : PaidIndex 31 1021 := by
  have sub : c1021bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1021bounds.Sublist Caps109u1.bounds)
  exact c1021tree.paid (domain := p109.wheel) (blocks := c1021bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1021 (by decide +kernel)
def c1022bounds : List (ℕ × ℕ) := [(4628,746),(4714,760),(4794,774),(4892,787),(4984,803),(5102,818),(5136,824),(5186,831),(5234,837),(5250,839),(5270,844),(5310,850),(5366,859),(5450,869),(5558,882),(5686,900),(5806,920),(5910,934)]
def c1022tree : CapTree := (.slab .leaf .leaf)
theorem c1022 : PaidIndex 31 1022 := by
  have sub : c1022bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1022bounds.Sublist Caps109u1.bounds)
  exact c1022tree.paid (domain := p109.wheel) (blocks := c1022bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1022 (by decide +kernel)
def c1023bounds : List (ℕ × ℕ) := [(4436,720),(4494,728),(4566,738),(4640,749),(4716,762),(4794,774),(4892,787),(4950,796),(4974,801),(4984,803),(5004,805),(5040,810),(5082,816),(5093,818),(5130,823),(5184,830),(5250,839),(5310,850),(5370,860),(5450,869),(5558,882),(5686,900),(5708,903)]
def c1023tree : CapTree := (.slab .leaf .leaf)
theorem c1023 : PaidIndex 31 1023 := by
  have sub : c1023bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1023bounds.Sublist Caps109u1.bounds)
  exact c1023tree.paid (domain := p109.wheel) (blocks := c1023bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1023 (by decide +kernel)
def c1024bounds : List (ℕ × ℕ) := [(4314,699),(4382,711),(4436,720),(4504,731),(4606,742),(4712,759),(4780,772),(4802,776),(4838,780),(4890,786),(4908,791),(4921,792),(4944,794),(4984,803),(5040,810),(5112,819),(5184,830),(5266,842),(5348,855),(5450,869),(5513,877)]
def c1024tree : CapTree := (.slab .leaf .leaf)
theorem c1024 : PaidIndex 31 1024 := by
  have sub : c1024bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1024bounds.Sublist Caps109u1.bounds)
  exact c1024tree.paid (domain := p109.wheel) (blocks := c1024bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1024 (by decide +kernel)
def c1025bounds : List (ℕ × ℕ) := [(4170,679),(4246,690),(4334,702),(4427,717),(4508,732),(4628,746),(4640,749),(4690,757),(4734,765),(4740,766),(4755,770),(4780,772),(4838,780),(4900,789),(4960,799),(5032,809),(5124,821),(5228,836),(5325,853)]
def c1025tree : CapTree := (.slab .leaf .leaf)
theorem c1025 : PaidIndex 31 1025 := by
  have sub : c1025bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1025bounds.Sublist Caps109u1.bounds)
  exact c1025tree.paid (domain := p109.wheel) (blocks := c1025bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1025 (by decide +kernel)
def c1026bounds : List (ℕ × ℕ) := [(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5143,827)]
def c1026tree : CapTree := .leaf
theorem c1026 : PaidIndex 31 1026 := by
  have sub : c1026bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1026bounds.Sublist Caps109u1.bounds)
  exact c1026tree.paid (domain := p109.wheel) (blocks := c1026bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1026 (by decide +kernel)
def c1027bounds : List (ℕ × ℕ) := [(3872,631),(3908,637),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(4967,800)]
def c1027tree : CapTree := .leaf
theorem c1027 : PaidIndex 31 1027 := by
  have sub : c1027bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1027bounds.Sublist Caps109u1.bounds)
  exact c1027tree.paid (domain := p109.wheel) (blocks := c1027bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1027 (by decide +kernel)
def c1028bounds : List (ℕ × ℕ) := [(3782,619),(3878,632),(3970,648),(4052,663),(4160,677),(4202,683),(4254,692),(4290,695),(4330,701),(4396,713),(4452,724),(4512,733),(4620,743),(4714,760),(4798,775)]
def c1028tree : CapTree := (.slab .leaf .leaf)
theorem c1028 : PaidIndex 31 1028 := by
  have sub : c1028bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1028bounds.Sublist Caps109u1.bounds)
  exact c1028tree.paid (domain := p109.wheel) (blocks := c1028bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1028 (by decide +kernel)
def c1029bounds : List (ℕ × ℕ) := [(3638,599),(3700,608),(3780,618),(3872,631),(3966,647),(4036,660),(4044,662),(4066,665),(4104,670),(4142,675),(4146,676),(4156,676),(4208,685),(4254,692),(4330,701),(4396,713),(4452,724),(4512,733),(4620,743),(4634,748)]
def c1029tree : CapTree := (.slab .leaf .leaf)
theorem c1029 : PaidIndex 31 1029 := by
  have sub : c1029bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1029bounds.Sublist Caps109u1.bounds)
  exact c1029tree.paid (domain := p109.wheel) (blocks := c1029bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1029 (by decide +kernel)
def c1030bounds : List (ℕ × ℕ) := [(3520,582),(3576,591),(3648,600),(3716,612),(3804,624),(3912,638),(3924,641),(3972,649),(4006,655),(4020,657),(4066,665),(4116,673),(4176,681),(4246,690),(4340,703),(4427,717),(4475,727)]
def c1030tree : CapTree := (.slab .leaf .leaf)
theorem c1030 : PaidIndex 31 1030 := by
  have sub : c1030bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1030bounds.Sublist Caps109u1.bounds)
  exact c1030tree.paid (domain := p109.wheel) (blocks := c1030bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1030 (by decide +kernel)
def c1031bounds : List (ℕ × ℕ) := [(3394,564),(3444,571),(3516,580),(3578,592),(3660,602),(3752,616),(3788,621),(3842,629),(3871,631),(3912,638),(3972,649),(4036,660),(4104,670),(4176,681),(4254,692),(4322,700)]
def c1031tree : CapTree := (.slab .leaf .leaf)
theorem c1031 : PaidIndex 31 1031 := by
  have sub : c1031bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1031bounds.Sublist Caps109u1.bounds)
  exact c1031tree.paid (domain := p109.wheel) (blocks := c1031bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1031 (by decide +kernel)
def c1032bounds : List (ℕ × ℕ) := [(3332,552),(3376,562),(3428,569),(3510,578),(3578,592),(3666,603),(3700,608),(3741,614),(3750,615),(3796,623),(3872,631),(3946,644),(4016,656),(4082,668),(4170,679),(4175,681)]
def c1032tree : CapTree := (.slab .leaf .leaf)
theorem c1032 : PaidIndex 31 1032 := by
  have sub : c1032bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1032bounds.Sublist Caps109u1.bounds)
  exact c1032tree.paid (domain := p109.wheel) (blocks := c1032bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1032 (by decide +kernel)
def c1033bounds : List (ℕ × ℕ) := [(3282,546),(3334,553),(3376,562),(3428,569),(3510,578),(3578,592),(3656,601),(3700,608),(3750,615),(3796,623),(3872,631),(3946,644),(4016,656),(4079,668)]
def c1033tree : CapTree := (.slab .leaf .leaf)
theorem c1033 : PaidIndex 31 1033 := by
  have sub : c1033bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1033bounds.Sublist Caps109u1.bounds)
  exact c1033tree.paid (domain := p109.wheel) (blocks := c1033bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1033 (by decide +kernel)
def c1034bounds : List (ℕ × ℕ) := [(3170,530),(3216,537),(3276,544),(3342,555),(3410,566),(3504,577),(3526,583),(3566,589),(3586,593),(3615,595),(3618,595),(3668,604),(3716,612),(3786,620),(3878,632),(3966,647),(4032,659)]
def c1034tree : CapTree := (.slab .leaf .leaf)
theorem c1034 : PaidIndex 31 1034 := by
  have sub : c1034bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1034bounds.Sublist Caps109u1.bounds)
  exact c1034tree.paid (domain := p109.wheel) (blocks := c1034bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1034 (by decide +kernel)
def c1035bounds : List (ℕ × ℕ) := [(3086,513),(3140,523),(3182,532),(3236,539),(3312,549),(3372,561),(3394,564),(3416,567),(3444,571),(3446,572),(3493,576),(3500,576),(3542,585),(3578,592),(3632,598),(3684,607),(3752,616),(3834,627),(3894,635)]
def c1035tree : CapTree := (.slab .leaf .leaf)
theorem c1035 : PaidIndex 31 1035 := by
  have sub : c1035bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1035bounds.Sublist Caps109u1.bounds)
  exact c1035tree.paid (domain := p109.wheel) (blocks := c1035bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1035 (by decide +kernel)
def c1036bounds : List (ℕ × ℕ) := [(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3056,509),(3086,513),(3116,518),(3140,523),(3156,527),(3170,530),(3182,532),(3204,534),(3222,538),(3246,541),(3278,545),(3320,550),(3347,556),(3376,562),(3416,567),(3458,574),(3518,581),(3576,591),(3648,600),(3736,613),(3761,617)]
def c1036tree : CapTree := .leaf
theorem c1036 : PaidIndex 31 1036 := by
  have sub : c1036bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1036bounds.Sublist Caps109u1.bounds)
  exact c1036tree.paid (domain := p109.wheel) (blocks := c1036bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1036 (by decide +kernel)
def c1037bounds : List (ℕ × ℕ) := [(2880,482),(2946,491),(3002,502),(3084,512),(3152,526),(3170,530),(3186,533),(3210,535),(3216,537),(3236,539),(3262,543),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3633,599)]
def c1037tree : CapTree := (.slab .leaf .leaf)
theorem c1037 : PaidIndex 31 1037 := by
  have sub : c1037bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1037bounds.Sublist Caps109u1.bounds)
  exact c1037tree.paid (domain := p109.wheel) (blocks := c1037bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1037 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1014, c1014⟩,⟨1015, c1015⟩,⟨1016, c1016⟩,⟨1017, c1017⟩,⟨1018, c1018⟩,⟨1019, c1019⟩,⟨1020, c1020⟩,⟨1021, c1021⟩,⟨1022, c1022⟩,⟨1023, c1023⟩,⟨1024, c1024⟩,⟨1025, c1025⟩,⟨1026, c1026⟩,⟨1027, c1027⟩,⟨1028, c1028⟩,⟨1029, c1029⟩,⟨1030, c1030⟩,⟨1031, c1031⟩,⟨1032, c1032⟩,⟨1033, c1033⟩,⟨1034, c1034⟩,⟨1035, c1035⟩,⟨1036, c1036⟩,⟨1037, c1037⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1038bounds : List (ℕ × ℕ) := [(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3086,513),(3110,517),(3131,520),(3152,526),(3158,528),(3182,532),(3212,536),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3509,578)]
def c1038tree : CapTree := (.slab .leaf .leaf)
theorem c1038 : PaidIndex 31 1038 := by
  have sub : c1038bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1038bounds.Sublist Caps109u1.bounds)
  exact c1038tree.paid (domain := p109.wheel) (blocks := c1038bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1038 (by decide +kernel)
def c1039bounds : List (ℕ × ℕ) := [(2694,456),(2750,464),(2820,474),(2910,486),(2994,500),(3000,501),(3045,507),(3056,509),(3126,519),(3180,531),(3240,540),(3320,550),(3389,563)]
def c1039tree : CapTree := (.slab .leaf .leaf)
theorem c1039 : PaidIndex 31 1039 := by
  have sub : c1039bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1039bounds.Sublist Caps109u1.bounds)
  exact c1039tree.paid (domain := p109.wheel) (blocks := c1039bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1039 (by decide +kernel)
def c1040bounds : List (ℕ × ℕ) := [(2670,451),(2722,460),(2792,469),(2874,481),(2943,491),(2960,494),(3010,503),(3072,511),(3136,522),(3186,533),(3246,541),(3273,544)]
def c1040tree : CapTree := (.slab .leaf .leaf)
theorem c1040 : PaidIndex 31 1040 := by
  have sub : c1040bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1040bounds.Sublist Caps109u1.bounds)
  exact c1040tree.paid (domain := p109.wheel) (blocks := c1040bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1040 (by decide +kernel)
def c1041bounds : List (ℕ × ℕ) := [(2568,435),(2586,437),(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3235,539)]
def c1041tree : CapTree := .leaf
theorem c1041 : PaidIndex 31 1041 := by
  have sub : c1041bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1041bounds.Sublist Caps109u1.bounds)
  exact c1041tree.paid (domain := p109.wheel) (blocks := c1041bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1041 (by decide +kernel)
def c1042bounds : List (ℕ × ℕ) := [(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3161,529)]
def c1042tree : CapTree := .leaf
theorem c1042 : PaidIndex 31 1042 := by
  have sub : c1042bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1042bounds.Sublist Caps109u1.bounds)
  exact c1042tree.paid (domain := p109.wheel) (blocks := c1042bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1042 (by decide +kernel)
def c1043bounds : List (ℕ × ℕ) := [(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3053,508)]
def c1043tree : CapTree := .leaf
theorem c1043 : PaidIndex 31 1043 := by
  have sub : c1043bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1043bounds.Sublist Caps109u1.bounds)
  exact c1043tree.paid (domain := p109.wheel) (blocks := c1043bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1043 (by decide +kernel)
def c1044bounds : List (ℕ × ℕ) := [(2326,395),(2342,398),(2366,401),(2386,405),(2410,408),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(2949,493)]
def c1044tree : CapTree := .leaf
theorem c1044 : PaidIndex 31 1044 := by
  have sub : c1044bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1044bounds.Sublist Caps109u1.bounds)
  exact c1044tree.paid (domain := p109.wheel) (blocks := c1044bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1044 (by decide +kernel)
def c1045bounds : List (ℕ × ℕ) := [(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2848,480)]
def c1045tree : CapTree := .leaf
theorem c1045 : PaidIndex 31 1045 := by
  have sub : c1045bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1045bounds.Sublist Caps109u1.bounds)
  exact c1045tree.paid (domain := p109.wheel) (blocks := c1045bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1045 (by decide +kernel)
def c1046bounds : List (ℕ × ℕ) := [(2194,377),(2246,383),(2312,392),(2380,404),(2444,412),(2456,415),(2479,419),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2751,465)]
def c1046tree : CapTree := (.slab .leaf .leaf)
theorem c1046 : PaidIndex 31 1046 := by
  have sub : c1046bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1046bounds.Sublist Caps109u1.bounds)
  exact c1046tree.paid (domain := p109.wheel) (blocks := c1046bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1046 (by decide +kernel)
def c1047bounds : List (ℕ × ℕ) := [(2126,366),(2172,373),(2226,381),(2296,390),(2360,400),(2370,402),(2396,407),(2410,408),(2462,416),(2496,425),(2536,431),(2590,438),(2644,448),(2657,451)]
def c1047tree : CapTree := (.slab .leaf .leaf)
theorem c1047 : PaidIndex 31 1047 := by
  have sub : c1047bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1047bounds.Sublist Caps109u1.bounds)
  exact c1047tree.paid (domain := p109.wheel) (blocks := c1047bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1047 (by decide +kernel)
def c1048bounds : List (ℕ × ℕ) := [(2050,356),(2100,362),(2160,371),(2226,381),(2288,389),(2315,393),(2342,398),(2410,408),(2480,419),(2552,432),(2566,435)]
def c1048tree : CapTree := (.slab .leaf .leaf)
theorem c1048 : PaidIndex 31 1048 := by
  have sub : c1048bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1048bounds.Sublist Caps109u1.bounds)
  exact c1048tree.paid (domain := p109.wheel) (blocks := c1048bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1048 (by decide +kernel)
def c1049bounds : List (ℕ × ℕ) := [(1988,345),(2016,351),(2050,356),(2100,362),(2160,371),(2194,377),(2237,382),(2238,382),(2296,390),(2360,400),(2440,411),(2479,419)]
def c1049tree : CapTree := (.slab .leaf .leaf)
theorem c1049 : PaidIndex 31 1049 := by
  have sub : c1049bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1049bounds.Sublist Caps109u1.bounds)
  exact c1049tree.paid (domain := p109.wheel) (blocks := c1049bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1049 (by decide +kernel)
def c1050bounds : List (ℕ × ℕ) := [(1932,335),(1970,343),(2010,350),(2060,357),(2120,365),(2126,366),(2160,371),(2162,372),(2198,378),(2256,385),(2326,395),(2394,407)]
def c1050tree : CapTree := (.slab .leaf .leaf)
theorem c1050 : PaidIndex 31 1050 := by
  have sub : c1050bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1050bounds.Sublist Caps109u1.bounds)
  exact c1050tree.paid (domain := p109.wheel) (blocks := c1050bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1050 (by decide +kernel)
def c1051bounds : List (ℕ × ℕ) := [(1854,324),(1890,329),(1936,336),(1982,344),(2020,352),(2024,353),(2036,355),(2060,357),(2072,359),(2086,361),(2089,362),(2120,365),(2160,371),(2198,378),(2256,385),(2312,392)]
def c1051tree : CapTree := (.slab .leaf .leaf)
theorem c1051 : PaidIndex 31 1051 := by
  have sub : c1051bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1051bounds.Sublist Caps109u1.bounds)
  exact c1051tree.paid (domain := p109.wheel) (blocks := c1051bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1051 (by decide +kernel)
def c1052bounds : List (ℕ × ℕ) := [(1784,313),(1816,317),(1850,323),(1890,329),(1936,336),(1966,342),(1982,344),(1994,347),(2004,349),(2016,351),(2019,352),(2024,353),(2036,355),(2060,357),(2086,361),(2120,365),(2160,371),(2198,378),(2233,382)]
def c1052tree : CapTree := (.slab .leaf .leaf)
theorem c1052 : PaidIndex 31 1052 := by
  have sub : c1052bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1052bounds.Sublist Caps109u1.bounds)
  exact c1052tree.paid (domain := p109.wheel) (blocks := c1052bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1052 (by decide +kernel)
def c1053bounds : List (ℕ × ℕ) := [(1734,303),(1770,309),(1806,315),(1830,321),(1872,326),(1896,331),(1902,333),(1922,334),(1940,337),(1951,339),(1962,341),(1982,344),(2000,348),(2016,351),(2034,354),(2060,357),(2100,362),(2148,369),(2157,371)]
def c1053tree : CapTree := (.slab .leaf .leaf)
theorem c1053 : PaidIndex 31 1053 := by
  have sub : c1053bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1053bounds.Sublist Caps109u1.bounds)
  exact c1053tree.paid (domain := p109.wheel) (blocks := c1053bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1053 (by decide +kernel)
def c1054bounds : List (ℕ × ℕ) := [(1696,297),(1730,302),(1770,309),(1812,316),(1850,323),(1854,324),(1872,326),(1885,329),(1890,329),(1898,332),(1922,334),(1944,338),(1966,342),(1992,346),(2010,350),(2034,354),(2064,358),(2083,361)]
def c1054tree : CapTree := (.slab .leaf .leaf)
theorem c1054 : PaidIndex 31 1054 := by
  have sub : c1054bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1054bounds.Sublist Caps109u1.bounds)
  exact c1054tree.paid (domain := p109.wheel) (blocks := c1054bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1054 (by decide +kernel)
def c1055bounds : List (ℕ × ℕ) := [(1682,294),(1722,300),(1760,307),(1802,314),(1830,321),(1832,322),(1842,323),(1854,324),(1882,328),(1902,333),(1936,336),(1940,337),(1962,341),(1988,345),(2010,350),(2034,354),(2036,355)]
def c1055tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c1055 : PaidIndex 31 1055 := by
  have sub : c1055bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1055bounds.Sublist Caps109u1.bounds)
  exact c1055tree.paid (domain := p109.wheel) (blocks := c1055bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1055 (by decide +kernel)
def c1056bounds : List (ℕ × ℕ) := [(1610,285),(1636,288),(1680,293),(1726,301),(1770,309),(1776,311),(1802,314),(1816,317),(1820,318),(1821,319),(1832,322),(1854,324),(1882,328),(1902,333),(1936,336),(1966,342),(1994,347),(2012,351)]
def c1056tree : CapTree := (.slab .leaf .leaf)
theorem c1056 : PaidIndex 31 1056 := by
  have sub : c1056bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1056bounds.Sublist Caps109u1.bounds)
  exact c1056tree.paid (domain := p109.wheel) (blocks := c1056bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1056 (by decide +kernel)
def c1057bounds : List (ℕ × ℕ) := [(1562,276),(1580,280),(1602,283),(1630,287),(1672,292),(1722,300),(1726,301),(1750,305),(1760,307),(1772,310),(1802,314),(1824,319),(1850,323),(1876,327),(1898,332),(1936,336),(1943,338)]
def c1057tree : CapTree := (.slab .leaf .leaf)
theorem c1057 : PaidIndex 31 1057 := by
  have sub : c1057bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1057bounds.Sublist Caps109u1.bounds)
  exact c1057tree.paid (domain := p109.wheel) (blocks := c1057bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1057 (by decide +kernel)
def c1058bounds : List (ℕ × ℕ) := [(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1662,291),(1688,295),(1696,297),(1701,299),(1706,299),(1734,303),(1764,308),(1784,313),(1812,316),(1830,321),(1866,325),(1877,328)]
def c1058tree : CapTree := (.slab .leaf .leaf)
theorem c1058 : PaidIndex 31 1058 := by
  have sub : c1058bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1058bounds.Sublist Caps109u1.bounds)
  exact c1058tree.paid (domain := p109.wheel) (blocks := c1058bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1058 (by decide +kernel)
def c1059bounds : List (ℕ × ℕ) := [(1476,257),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1813,317)]
def c1059tree : CapTree := .leaf
theorem c1059 : PaidIndex 31 1059 := by
  have sub : c1059bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1059bounds.Sublist Caps109u1.bounds)
  exact c1059tree.paid (domain := p109.wheel) (blocks := c1059bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1059 (by decide +kernel)
def c1060bounds : List (ℕ × ℕ) := [(1430,249),(1470,256),(1502,263),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1751,306)]
def c1060tree : CapTree := .leaf
theorem c1060 : PaidIndex 31 1060 := by
  have sub : c1060bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1060bounds.Sublist Caps109u1.bounds)
  exact c1060tree.paid (domain := p109.wheel) (blocks := c1060bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1060 (by decide +kernel)
def c1061bounds : List (ℕ × ℕ) := [(1376,241),(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1691,296)]
def c1061tree : CapTree := .leaf
theorem c1061 : PaidIndex 31 1061 := by
  have sub : c1061bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1061bounds.Sublist Caps109u1.bounds)
  exact c1061tree.paid (domain := p109.wheel) (blocks := c1061bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1061 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1038, c1038⟩,⟨1039, c1039⟩,⟨1040, c1040⟩,⟨1041, c1041⟩,⟨1042, c1042⟩,⟨1043, c1043⟩,⟨1044, c1044⟩,⟨1045, c1045⟩,⟨1046, c1046⟩,⟨1047, c1047⟩,⟨1048, c1048⟩,⟨1049, c1049⟩,⟨1050, c1050⟩,⟨1051, c1051⟩,⟨1052, c1052⟩,⟨1053, c1053⟩,⟨1054, c1054⟩,⟨1055, c1055⟩,⟨1056, c1056⟩,⟨1057, c1057⟩,⟨1058, c1058⟩,⟨1059, c1059⟩,⟨1060, c1060⟩,⟨1061, c1061⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1062bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1633,288)]
def c1062tree : CapTree := .leaf
theorem c1062 : PaidIndex 31 1062 := by
  have sub : c1062bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1062bounds.Sublist Caps109u1.bounds)
  exact c1062tree.paid (domain := p109.wheel) (blocks := c1062bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1062 (by decide +kernel)
def c1063bounds : List (ℕ × ℕ) := [(1340,233),(1370,240),(1410,246),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1615,286)]
def c1063tree : CapTree := .leaf
theorem c1063 : PaidIndex 31 1063 := by
  have sub : c1063bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1063bounds.Sublist Caps109u1.bounds)
  exact c1063tree.paid (domain := p109.wheel) (blocks := c1063bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1063 (by decide +kernel)
def c1064bounds : List (ℕ × ℕ) := [(1284,225),(1320,230),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1578,280)]
def c1064tree : CapTree := .leaf
theorem c1064 : PaidIndex 31 1064 := by
  have sub : c1064bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1064bounds.Sublist Caps109u1.bounds)
  exact c1064tree.paid (domain := p109.wheel) (blocks := c1064bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1064 (by decide +kernel)
def c1065bounds : List (ℕ × ℕ) := [(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1448,252),(1490,260),(1524,265)]
def c1065tree : CapTree := .leaf
theorem c1065 : PaidIndex 31 1065 := by
  have sub : c1065bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1065bounds.Sublist Caps109u1.bounds)
  exact c1065tree.paid (domain := p109.wheel) (blocks := c1065bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1065 (by decide +kernel)
def c1066bounds : List (ℕ × ℕ) := [(1202,212),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1472,257)]
def c1066tree : CapTree := .leaf
theorem c1066 : PaidIndex 31 1066 := by
  have sub : c1066bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1066bounds.Sublist Caps109u1.bounds)
  exact c1066tree.paid (domain := p109.wheel) (blocks := c1066bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1066 (by decide +kernel)
def c1067bounds : List (ℕ × ℕ) := [(1164,205),(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1421,248)]
def c1067tree : CapTree := .leaf
theorem c1067 : PaidIndex 31 1067 := by
  have sub : c1067bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1067bounds.Sublist Caps109u1.bounds)
  exact c1067tree.paid (domain := p109.wheel) (blocks := c1067bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1067 (by decide +kernel)
def c1068bounds : List (ℕ × ℕ) := [(1124,199),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1373,241)]
def c1068tree : CapTree := .leaf
theorem c1068 : PaidIndex 31 1068 := by
  have sub : c1068bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1068bounds.Sublist Caps109u1.bounds)
  exact c1068tree.paid (domain := p109.wheel) (blocks := c1068bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1068 (by decide +kernel)
def c1069bounds : List (ℕ × ℕ) := [(1084,192),(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1326,232)]
def c1069tree : CapTree := .leaf
theorem c1069 : PaidIndex 31 1069 := by
  have sub : c1069bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1069bounds.Sublist Caps109u1.bounds)
  exact c1069tree.paid (domain := p109.wheel) (blocks := c1069bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1069 (by decide +kernel)
def c1070bounds : List (ℕ × ℕ) := [(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1281,225)]
def c1070tree : CapTree := .leaf
theorem c1070 : PaidIndex 31 1070 := by
  have sub : c1070bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1070bounds.Sublist Caps109u1.bounds)
  exact c1070tree.paid (domain := p109.wheel) (blocks := c1070bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1070 (by decide +kernel)
def c1071bounds : List (ℕ × ℕ) := [(1010,180),(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1237,218)]
def c1071tree : CapTree := .leaf
theorem c1071 : PaidIndex 31 1071 := by
  have sub : c1071bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1071bounds.Sublist Caps109u1.bounds)
  exact c1071tree.paid (domain := p109.wheel) (blocks := c1071bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1071 (by decide +kernel)
def c1072bounds : List (ℕ × ℕ) := [(976,174),(994,177),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1195,211)]
def c1072tree : CapTree := .leaf
theorem c1072 : PaidIndex 31 1072 := by
  have sub : c1072bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1072bounds.Sublist Caps109u1.bounds)
  exact c1072tree.paid (domain := p109.wheel) (blocks := c1072bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1072 (by decide +kernel)
def c1073bounds : List (ℕ × ℕ) := [(942,169),(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1154,205)]
def c1073tree : CapTree := .leaf
theorem c1073 : PaidIndex 31 1073 := by
  have sub : c1073bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1073bounds.Sublist Caps109u1.bounds)
  exact c1073tree.paid (domain := p109.wheel) (blocks := c1073bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1073 (by decide +kernel)
def c1074bounds : List (ℕ × ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1115,197)]
def c1074tree : CapTree := .leaf
theorem c1074 : PaidIndex 31 1074 := by
  have sub : c1074bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1074bounds.Sublist Caps109u1.bounds)
  exact c1074tree.paid (domain := p109.wheel) (blocks := c1074bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1074 (by decide +kernel)
def c1075bounds : List (ℕ × ℕ) := [(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1076,191)]
def c1075tree : CapTree := .leaf
theorem c1075 : PaidIndex 31 1075 := by
  have sub : c1075bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1075bounds.Sublist Caps109u1.bounds)
  exact c1075tree.paid (domain := p109.wheel) (blocks := c1075bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1075 (by decide +kernel)
def c1076bounds : List (ℕ × ℕ) := [(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1020,182),(1040,186)]
def c1076tree : CapTree := .leaf
theorem c1076 : PaidIndex 31 1076 := by
  have sub : c1076bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1076bounds.Sublist Caps109u1.bounds)
  exact c1076tree.paid (domain := p109.wheel) (blocks := c1076bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1076 (by decide +kernel)
def c1077bounds : List (ℕ × ℕ) := [(848,154),(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1016,181)]
def c1077tree : CapTree := .leaf
theorem c1077 : PaidIndex 31 1077 := by
  have sub : c1077bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1077bounds.Sublist Caps109u1.bounds)
  exact c1077tree.paid (domain := p109.wheel) (blocks := c1077bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1077 (by decide +kernel)
def c1078bounds : List (ℕ × ℕ) := [(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1004,179)]
def c1078tree : CapTree := .leaf
theorem c1078 : PaidIndex 31 1078 := by
  have sub : c1078bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1078bounds.Sublist Caps109u1.bounds)
  exact c1078tree.paid (domain := p109.wheel) (blocks := c1078bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1078 (by decide +kernel)
def c1079bounds : List (ℕ × ℕ) := [(800,145),(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(970,174)]
def c1079tree : CapTree := .leaf
theorem c1079 : PaidIndex 31 1079 := by
  have sub : c1079bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1079bounds.Sublist Caps109u1.bounds)
  exact c1079tree.paid (domain := p109.wheel) (blocks := c1079bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1079 (by decide +kernel)
def c1080bounds : List (ℕ × ℕ) := [(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(937,169)]
def c1080tree : CapTree := .leaf
theorem c1080 : PaidIndex 31 1080 := by
  have sub : c1080bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1080bounds.Sublist Caps109u1.bounds)
  exact c1080tree.paid (domain := p109.wheel) (blocks := c1080bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1080 (by decide +kernel)
def c1081bounds : List (ℕ × ℕ) := [(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(905,164)]
def c1081tree : CapTree := .leaf
theorem c1081 : PaidIndex 31 1081 := by
  have sub : c1081bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1081bounds.Sublist Caps109u1.bounds)
  exact c1081tree.paid (domain := p109.wheel) (blocks := c1081bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1081 (by decide +kernel)
def c1082bounds : List (ℕ × ℕ) := [(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(874,159)]
def c1082tree : CapTree := .leaf
theorem c1082 : PaidIndex 31 1082 := by
  have sub : c1082bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1082bounds.Sublist Caps109u1.bounds)
  exact c1082tree.paid (domain := p109.wheel) (blocks := c1082bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1082 (by decide +kernel)
def c1083bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(844,154)]
def c1083tree : CapTree := .leaf
theorem c1083 : PaidIndex 31 1083 := by
  have sub : c1083bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1083bounds.Sublist Caps109u1.bounds)
  exact c1083tree.paid (domain := p109.wheel) (blocks := c1083bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1083 (by decide +kernel)
def c1084bounds : List (ℕ × ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(815,149)]
def c1084tree : CapTree := .leaf
theorem c1084 : PaidIndex 31 1084 := by
  have sub : c1084bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1084bounds.Sublist Caps109u1.bounds)
  exact c1084tree.paid (domain := p109.wheel) (blocks := c1084bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1084 (by decide +kernel)
def c1085bounds : List (ℕ × ℕ) := [(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(806,146)]
def c1085tree : CapTree := .leaf
theorem c1085 : PaidIndex 31 1085 := by
  have sub : c1085bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1085bounds.Sublist Caps109u1.bounds)
  exact c1085tree.paid (domain := p109.wheel) (blocks := c1085bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1085 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1062, c1062⟩,⟨1063, c1063⟩,⟨1064, c1064⟩,⟨1065, c1065⟩,⟨1066, c1066⟩,⟨1067, c1067⟩,⟨1068, c1068⟩,⟨1069, c1069⟩,⟨1070, c1070⟩,⟨1071, c1071⟩,⟨1072, c1072⟩,⟨1073, c1073⟩,⟨1074, c1074⟩,⟨1075, c1075⟩,⟨1076, c1076⟩,⟨1077, c1077⟩,⟨1078, c1078⟩,⟨1079, c1079⟩,⟨1080, c1080⟩,⟨1081, c1081⟩,⟨1082, c1082⟩,⟨1083, c1083⟩,⟨1084, c1084⟩,⟨1085, c1085⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1086bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(787,143)]
def c1086tree : CapTree := .leaf
theorem c1086 : PaidIndex 31 1086 := by
  have sub : c1086bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1086bounds.Sublist Caps109u1.bounds)
  exact c1086tree.paid (domain := p109.wheel) (blocks := c1086bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1086 (by decide +kernel)
def c1087bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(761,139)]
def c1087tree : CapTree := .leaf
theorem c1087 : PaidIndex 31 1087 := by
  have sub : c1087bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1087bounds.Sublist Caps109u1.bounds)
  exact c1087tree.paid (domain := p109.wheel) (blocks := c1087bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1087 (by decide +kernel)
def c1088bounds : List (ℕ × ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(735,135)]
def c1088tree : CapTree := .leaf
theorem c1088 : PaidIndex 31 1088 := by
  have sub : c1088bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1088bounds.Sublist Caps109u1.bounds)
  exact c1088tree.paid (domain := p109.wheel) (blocks := c1088bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1088 (by decide +kernel)
def c1089bounds : List (ℕ × ℕ) := [(586,109),(594,110),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(656,121),(662,123),(672,124),(680,126),(692,128),(708,130),(709,131)]
def c1089tree : CapTree := .leaf
theorem c1089 : PaidIndex 31 1089 := by
  have sub : c1089bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1089bounds.Sublist Caps109u1.bounds)
  exact c1089tree.paid (domain := p109.wheel) (blocks := c1089bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1089 (by decide +kernel)
def c1090bounds : List (ℕ × ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(685,127)]
def c1090tree : CapTree := .leaf
theorem c1090 : PaidIndex 31 1090 := by
  have sub : c1090bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1090bounds.Sublist Caps109u1.bounds)
  exact c1090tree.paid (domain := p109.wheel) (blocks := c1090bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1090 (by decide +kernel)
def c1091bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(662,123)]
def c1091tree : CapTree := .leaf
theorem c1091 : PaidIndex 31 1091 := by
  have sub : c1091bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1091bounds.Sublist Caps109u1.bounds)
  exact c1091tree.paid (domain := p109.wheel) (blocks := c1091bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1091 (by decide +kernel)
def c1092bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(639,118)]
def c1092tree : CapTree := .leaf
theorem c1092 : PaidIndex 31 1092 := by
  have sub : c1092bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1092bounds.Sublist Caps109u1.bounds)
  exact c1092tree.paid (domain := p109.wheel) (blocks := c1092bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1092 (by decide +kernel)
def c1093bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(617,115)]
def c1093tree : CapTree := .leaf
theorem c1093 : PaidIndex 31 1093 := by
  have sub : c1093bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1093bounds.Sublist Caps109u1.bounds)
  exact c1093tree.paid (domain := p109.wheel) (blocks := c1093bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1093 (by decide +kernel)
def c1094bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(596,111)]
def c1094tree : CapTree := .leaf
theorem c1094 : PaidIndex 31 1094 := by
  have sub : c1094bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1094bounds.Sublist Caps109u1.bounds)
  exact c1094tree.paid (domain := p109.wheel) (blocks := c1094bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1094 (by decide +kernel)
def c1095bounds : List (ℕ × ℕ) := [(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108)]
def c1095tree : CapTree := .leaf
theorem c1095 : PaidIndex 31 1095 := by
  have sub : c1095bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1095bounds.Sublist Caps109u1.bounds)
  exact c1095tree.paid (domain := p109.wheel) (blocks := c1095bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1095 (by decide +kernel)
def c1096bounds : List (ℕ × ℕ) := [(462,88),(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(556,105)]
def c1096tree : CapTree := .leaf
theorem c1096 : PaidIndex 31 1096 := by
  have sub : c1096bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1096bounds.Sublist Caps109u1.bounds)
  exact c1096tree.paid (domain := p109.wheel) (blocks := c1096bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1096 (by decide +kernel)
def c1097bounds : List (ℕ × ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(537,101)]
def c1097tree : CapTree := .leaf
theorem c1097 : PaidIndex 31 1097 := by
  have sub : c1097bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1097bounds.Sublist Caps109u1.bounds)
  exact c1097tree.paid (domain := p109.wheel) (blocks := c1097bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1097 (by decide +kernel)
def c1098bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(519,99)]
def c1098tree : CapTree := .leaf
theorem c1098 : PaidIndex 31 1098 := by
  have sub : c1098bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1098bounds.Sublist Caps109u1.bounds)
  exact c1098tree.paid (domain := p109.wheel) (blocks := c1098bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1098 (by decide +kernel)
def c1099bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(507,96)]
def c1099tree : CapTree := .leaf
theorem c1099 : PaidIndex 31 1099 := by
  have sub : c1099bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1099bounds.Sublist Caps109u1.bounds)
  exact c1099tree.paid (domain := p109.wheel) (blocks := c1099bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1099 (by decide +kernel)
def c1100bounds : List (ℕ × ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(501,94)]
def c1100tree : CapTree := .leaf
theorem c1100 : PaidIndex 31 1100 := by
  have sub : c1100bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1100bounds.Sublist Caps109u1.bounds)
  exact c1100tree.paid (domain := p109.wheel) (blocks := c1100bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1100 (by decide +kernel)
def c1101bounds : List (ℕ × ℕ) := [(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(484,93)]
def c1101tree : CapTree := .leaf
theorem c1101 : PaidIndex 31 1101 := by
  have sub : c1101bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1101bounds.Sublist Caps109u1.bounds)
  exact c1101tree.paid (domain := p109.wheel) (blocks := c1101bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1101 (by decide +kernel)
def c1102bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(468,89)]
def c1102tree : CapTree := .leaf
theorem c1102 : PaidIndex 31 1102 := by
  have sub : c1102bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1102bounds.Sublist Caps109u1.bounds)
  exact c1102tree.paid (domain := p109.wheel) (blocks := c1102bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1102 (by decide +kernel)
def c1103bounds : List (ℕ × ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(452,87)]
def c1103tree : CapTree := .leaf
theorem c1103 : PaidIndex 31 1103 := by
  have sub : c1103bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1103bounds.Sublist Caps109u1.bounds)
  exact c1103tree.paid (domain := p109.wheel) (blocks := c1103bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1103 (by decide +kernel)
def c1104bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(436,83)]
def c1104tree : CapTree := .leaf
theorem c1104 : PaidIndex 31 1104 := by
  have sub : c1104bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1104bounds.Sublist Caps109u1.bounds)
  exact c1104tree.paid (domain := p109.wheel) (blocks := c1104bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1104 (by decide +kernel)
def c1105bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(421,80)]
def c1105tree : CapTree := .leaf
theorem c1105 : PaidIndex 31 1105 := by
  have sub : c1105bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1105bounds.Sublist Caps109u1.bounds)
  exact c1105tree.paid (domain := p109.wheel) (blocks := c1105bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1105 (by decide +kernel)
def c1106bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(407,78)]
def c1106tree : CapTree := .leaf
theorem c1106 : PaidIndex 31 1106 := by
  have sub : c1106bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1106bounds.Sublist Caps109u1.bounds)
  exact c1106tree.paid (domain := p109.wheel) (blocks := c1106bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1106 (by decide +kernel)
def c1107bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(402,78)]
def c1107tree : CapTree := .leaf
theorem c1107 : PaidIndex 31 1107 := by
  have sub : c1107bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1107bounds.Sublist Caps109u1.bounds)
  exact c1107tree.paid (domain := p109.wheel) (blocks := c1107bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1107 (by decide +kernel)
def c1108bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(393,76)]
def c1108tree : CapTree := .leaf
theorem c1108 : PaidIndex 31 1108 := by
  have sub : c1108bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1108bounds.Sublist Caps109u1.bounds)
  exact c1108tree.paid (domain := p109.wheel) (blocks := c1108bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1108 (by decide +kernel)
def c1109bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(380,73)]
def c1109tree : CapTree := .leaf
theorem c1109 : PaidIndex 31 1109 := by
  have sub : c1109bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1109bounds.Sublist Caps109u1.bounds)
  exact c1109tree.paid (domain := p109.wheel) (blocks := c1109bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1109 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1086, c1086⟩,⟨1087, c1087⟩,⟨1088, c1088⟩,⟨1089, c1089⟩,⟨1090, c1090⟩,⟨1091, c1091⟩,⟨1092, c1092⟩,⟨1093, c1093⟩,⟨1094, c1094⟩,⟨1095, c1095⟩,⟨1096, c1096⟩,⟨1097, c1097⟩,⟨1098, c1098⟩,⟨1099, c1099⟩,⟨1100, c1100⟩,⟨1101, c1101⟩,⟨1102, c1102⟩,⟨1103, c1103⟩,⟨1104, c1104⟩,⟨1105, c1105⟩,⟨1106, c1106⟩,⟨1107, c1107⟩,⟨1108, c1108⟩,⟨1109, c1109⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1110bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(367,71)]
def c1110tree : CapTree := .leaf
theorem c1110 : PaidIndex 31 1110 := by
  have sub : c1110bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1110bounds.Sublist Caps109u1.bounds)
  exact c1110tree.paid (domain := p109.wheel) (blocks := c1110bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1110 (by decide +kernel)
def c1111bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(354,68)]
def c1111tree : CapTree := .leaf
theorem c1111 : PaidIndex 31 1111 := by
  have sub : c1111bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1111bounds.Sublist Caps109u1.bounds)
  exact c1111tree.paid (domain := p109.wheel) (blocks := c1111bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1111 (by decide +kernel)
def c1112bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(342,66)]
def c1112tree : CapTree := .leaf
theorem c1112 : PaidIndex 31 1112 := by
  have sub : c1112bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1112bounds.Sublist Caps109u1.bounds)
  exact c1112tree.paid (domain := p109.wheel) (blocks := c1112bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1112 (by decide +kernel)
def c1113bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(330,64)]
def c1113tree : CapTree := .leaf
theorem c1113 : PaidIndex 31 1113 := by
  have sub : c1113bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1113bounds.Sublist Caps109u1.bounds)
  exact c1113tree.paid (domain := p109.wheel) (blocks := c1113bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1113 (by decide +kernel)
def c1114bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(319,63)]
def c1114tree : CapTree := .leaf
theorem c1114 : PaidIndex 31 1114 := by
  have sub : c1114bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1114bounds.Sublist Caps109u1.bounds)
  exact c1114tree.paid (domain := p109.wheel) (blocks := c1114bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1114 (by decide +kernel)
def c1115bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(308,61)]
def c1115tree : CapTree := .leaf
theorem c1115 : PaidIndex 31 1115 := by
  have sub : c1115bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1115bounds.Sublist Caps109u1.bounds)
  exact c1115tree.paid (domain := p109.wheel) (blocks := c1115bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1115 (by decide +kernel)
def c1116bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(298,59)]
def c1116tree : CapTree := .leaf
theorem c1116 : PaidIndex 31 1116 := by
  have sub : c1116bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1116bounds.Sublist Caps109u1.bounds)
  exact c1116tree.paid (domain := p109.wheel) (blocks := c1116bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1116 (by decide +kernel)
def c1117bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57)]
def c1117tree : CapTree := .leaf
theorem c1117 : PaidIndex 31 1117 := by
  have sub : c1117bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1117bounds.Sublist Caps109u1.bounds)
  exact c1117tree.paid (domain := p109.wheel) (blocks := c1117bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1117 (by decide +kernel)
def c1118bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56)]
def c1118tree : CapTree := .leaf
theorem c1118 : PaidIndex 31 1118 := by
  have sub : c1118bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1118bounds.Sublist Caps109u1.bounds)
  exact c1118tree.paid (domain := p109.wheel) (blocks := c1118bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1118 (by decide +kernel)
def c1119bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(268,54)]
def c1119tree : CapTree := .leaf
theorem c1119 : PaidIndex 31 1119 := by
  have sub : c1119bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1119bounds.Sublist Caps109u1.bounds)
  exact c1119tree.paid (domain := p109.wheel) (blocks := c1119bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1119 (by decide +kernel)
def c1120bounds : List (ℕ × ℕ) := [(230,47),(242,49),(252,51),(259,52)]
def c1120tree : CapTree := .leaf
theorem c1120 : PaidIndex 31 1120 := by
  have sub : c1120bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1120bounds.Sublist Caps109u1.bounds)
  exact c1120tree.paid (domain := p109.wheel) (blocks := c1120bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1120 (by decide +kernel)
def c1121bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(253,52)]
def c1121tree : CapTree := .leaf
theorem c1121 : PaidIndex 31 1121 := by
  have sub : c1121bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1121bounds.Sublist Caps109u1.bounds)
  exact c1121tree.paid (domain := p109.wheel) (blocks := c1121bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1121 (by decide +kernel)
def c1122bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(250,51)]
def c1122tree : CapTree := .leaf
theorem c1122 : PaidIndex 31 1122 := by
  have sub : c1122bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1122bounds.Sublist Caps109u1.bounds)
  exact c1122tree.paid (domain := p109.wheel) (blocks := c1122bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1122 (by decide +kernel)
def c1123bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49)]
def c1123tree : CapTree := .leaf
theorem c1123 : PaidIndex 31 1123 := by
  have sub : c1123bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1123bounds.Sublist Caps109u1.bounds)
  exact c1123tree.paid (domain := p109.wheel) (blocks := c1123bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1123 (by decide +kernel)
def c1124bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(234,48)]
def c1124tree : CapTree := .leaf
theorem c1124 : PaidIndex 31 1124 := by
  have sub : c1124bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1124bounds.Sublist Caps109u1.bounds)
  exact c1124tree.paid (domain := p109.wheel) (blocks := c1124bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1124 (by decide +kernel)
def c1125bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(226,47)]
def c1125tree : CapTree := .leaf
theorem c1125 : PaidIndex 31 1125 := by
  have sub : c1125bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1125bounds.Sublist Caps109u1.bounds)
  exact c1125tree.paid (domain := p109.wheel) (blocks := c1125bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1125 (by decide +kernel)
def c1126bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46)]
def c1126tree : CapTree := .leaf
theorem c1126 : PaidIndex 31 1126 := by
  have sub : c1126bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1126bounds.Sublist Caps109u1.bounds)
  exact c1126tree.paid (domain := p109.wheel) (blocks := c1126bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1126 (by decide +kernel)
def c1127bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(211,44)]
def c1127tree : CapTree := .leaf
theorem c1127 : PaidIndex 31 1127 := by
  have sub : c1127bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1127bounds.Sublist Caps109u1.bounds)
  exact c1127tree.paid (domain := p109.wheel) (blocks := c1127bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1127 (by decide +kernel)
def c1128bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(203,43)]
def c1128tree : CapTree := .leaf
theorem c1128 : PaidIndex 31 1128 := by
  have sub : c1128bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1128bounds.Sublist Caps109u1.bounds)
  exact c1128tree.paid (domain := p109.wheel) (blocks := c1128bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1128 (by decide +kernel)
def c1129bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(201,43)]
def c1129tree : CapTree := .leaf
theorem c1129 : PaidIndex 31 1129 := by
  have sub : c1129bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1129bounds.Sublist Caps109u1.bounds)
  exact c1129tree.paid (domain := p109.wheel) (blocks := c1129bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1129 (by decide +kernel)
def c1130bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41)]
def c1130tree : CapTree := .leaf
theorem c1130 : PaidIndex 31 1130 := by
  have sub : c1130bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1130bounds.Sublist Caps109u1.bounds)
  exact c1130tree.paid (domain := p109.wheel) (blocks := c1130bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1130 (by decide +kernel)
def c1131bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(190,41)]
def c1131tree : CapTree := .leaf
theorem c1131 : PaidIndex 31 1131 := by
  have sub : c1131bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1131bounds.Sublist Caps109u1.bounds)
  exact c1131tree.paid (domain := p109.wheel) (blocks := c1131bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1131 (by decide +kernel)
def c1132bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(183,39)]
def c1132tree : CapTree := .leaf
theorem c1132 : PaidIndex 31 1132 := by
  have sub : c1132bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1132bounds.Sublist Caps109u1.bounds)
  exact c1132tree.paid (domain := p109.wheel) (blocks := c1132bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1132 (by decide +kernel)
def c1133bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(177,38)]
def c1133tree : CapTree := .leaf
theorem c1133 : PaidIndex 31 1133 := by
  have sub : c1133bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1133bounds.Sublist Caps109u1.bounds)
  exact c1133tree.paid (domain := p109.wheel) (blocks := c1133bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1133 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1110, c1110⟩,⟨1111, c1111⟩,⟨1112, c1112⟩,⟨1113, c1113⟩,⟨1114, c1114⟩,⟨1115, c1115⟩,⟨1116, c1116⟩,⟨1117, c1117⟩,⟨1118, c1118⟩,⟨1119, c1119⟩,⟨1120, c1120⟩,⟨1121, c1121⟩,⟨1122, c1122⟩,⟨1123, c1123⟩,⟨1124, c1124⟩,⟨1125, c1125⟩,⟨1126, c1126⟩,⟨1127, c1127⟩,⟨1128, c1128⟩,⟨1129, c1129⟩,⟨1130, c1130⟩,⟨1131, c1131⟩,⟨1132, c1132⟩,⟨1133, c1133⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part07
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow31Part08
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c1134bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(171,37)]
def c1134tree : CapTree := .leaf
theorem c1134 : PaidIndex 31 1134 := by
  have sub : c1134bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1134bounds.Sublist Caps109u1.bounds)
  exact c1134tree.paid (domain := p109.wheel) (blocks := c1134bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1134 (by decide +kernel)
def c1135bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(165,36)]
def c1135tree : CapTree := .leaf
theorem c1135 : PaidIndex 31 1135 := by
  have sub : c1135bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1135bounds.Sublist Caps109u1.bounds)
  exact c1135tree.paid (domain := p109.wheel) (blocks := c1135bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1135 (by decide +kernel)
def c1136bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(160,35)]
def c1136tree : CapTree := .leaf
theorem c1136 : PaidIndex 31 1136 := by
  have sub : c1136bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1136bounds.Sublist Caps109u1.bounds)
  exact c1136tree.paid (domain := p109.wheel) (blocks := c1136bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1136 (by decide +kernel)
def c1137bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(154,33)]
def c1137tree : CapTree := .leaf
theorem c1137 : PaidIndex 31 1137 := by
  have sub : c1137bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1137bounds.Sublist Caps109u1.bounds)
  exact c1137tree.paid (domain := p109.wheel) (blocks := c1137bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1137 (by decide +kernel)
def c1138bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(149,32)]
def c1138tree : CapTree := .leaf
theorem c1138 : PaidIndex 31 1138 := by
  have sub : c1138bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1138bounds.Sublist Caps109u1.bounds)
  exact c1138tree.paid (domain := p109.wheel) (blocks := c1138bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1138 (by decide +kernel)
def c1139bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(144,31)]
def c1139tree : CapTree := .leaf
theorem c1139 : PaidIndex 31 1139 := by
  have sub : c1139bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1139bounds.Sublist Caps109u1.bounds)
  exact c1139tree.paid (domain := p109.wheel) (blocks := c1139bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1139 (by decide +kernel)
def c1140bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(139,30)]
def c1140tree : CapTree := .leaf
theorem c1140 : PaidIndex 31 1140 := by
  have sub : c1140bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1140bounds.Sublist Caps109u1.bounds)
  exact c1140tree.paid (domain := p109.wheel) (blocks := c1140bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1140 (by decide +kernel)
def c1141bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(134,29)]
def c1141tree : CapTree := .leaf
theorem c1141 : PaidIndex 31 1141 := by
  have sub : c1141bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1141bounds.Sublist Caps109u1.bounds)
  exact c1141tree.paid (domain := p109.wheel) (blocks := c1141bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1141 (by decide +kernel)
def c1142bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28)]
def c1142tree : CapTree := .leaf
theorem c1142 : PaidIndex 31 1142 := by
  have sub : c1142bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1142bounds.Sublist Caps109u1.bounds)
  exact c1142tree.paid (domain := p109.wheel) (blocks := c1142bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1142 (by decide +kernel)
def c1143bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(127,28)]
def c1143tree : CapTree := .leaf
theorem c1143 : PaidIndex 31 1143 := by
  have sub : c1143bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1143bounds.Sublist Caps109u1.bounds)
  exact c1143tree.paid (domain := p109.wheel) (blocks := c1143bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1143 (by decide +kernel)
def c1144bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(125,27)]
def c1144tree : CapTree := .leaf
theorem c1144 : PaidIndex 31 1144 := by
  have sub : c1144bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1144bounds.Sublist Caps109u1.bounds)
  exact c1144tree.paid (domain := p109.wheel) (blocks := c1144bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1144 (by decide +kernel)
def c1145bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(121,27)]
def c1145tree : CapTree := .leaf
theorem c1145 : PaidIndex 31 1145 := by
  have sub : c1145bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1145bounds.Sublist Caps109u1.bounds)
  exact c1145tree.paid (domain := p109.wheel) (blocks := c1145bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1145 (by decide +kernel)
def c1146bounds : List (ℕ × ℕ) := [(100,23),(110,24),(117,26)]
def c1146tree : CapTree := .leaf
theorem c1146 : PaidIndex 31 1146 := by
  have sub : c1146bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1146bounds.Sublist Caps109u1.bounds)
  exact c1146tree.paid (domain := p109.wheel) (blocks := c1146bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1146 (by decide +kernel)
def c1147bounds : List (ℕ × ℕ) := [(100,23),(110,24),(113,25)]
def c1147tree : CapTree := .leaf
theorem c1147 : PaidIndex 31 1147 := by
  have sub : c1147bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1147bounds.Sublist Caps109u1.bounds)
  exact c1147tree.paid (domain := p109.wheel) (blocks := c1147bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1147 (by decide +kernel)
def c1148bounds : List (ℕ × ℕ) := [(94,22),(100,23),(109,24)]
def c1148tree : CapTree := .leaf
theorem c1148 : PaidIndex 31 1148 := by
  have sub : c1148bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1148bounds.Sublist Caps109u1.bounds)
  exact c1148tree.paid (domain := p109.wheel) (blocks := c1148bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1148 (by decide +kernel)
def c1149bounds : List (ℕ × ℕ) := [(94,22),(100,23),(105,24)]
def c1149tree : CapTree := .leaf
theorem c1149 : PaidIndex 31 1149 := by
  have sub : c1149bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1149bounds.Sublist Caps109u1.bounds)
  exact c1149tree.paid (domain := p109.wheel) (blocks := c1149bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1149 (by decide +kernel)
def c1150bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(102,24)]
def c1150tree : CapTree := .leaf
theorem c1150 : PaidIndex 31 1150 := by
  have sub : c1150bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1150bounds.Sublist Caps109u1.bounds)
  exact c1150tree.paid (domain := p109.wheel) (blocks := c1150bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1150 (by decide +kernel)
def c1151bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(101,24)]
def c1151tree : CapTree := .leaf
theorem c1151 : PaidIndex 31 1151 := by
  have sub : c1151bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1151bounds.Sublist Caps109u1.bounds)
  exact c1151tree.paid (domain := p109.wheel) (blocks := c1151bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1151 (by decide +kernel)
def c1152bounds : List (ℕ × ℕ) := [(90,21),(94,22),(98,23)]
def c1152tree : CapTree := .leaf
theorem c1152 : PaidIndex 31 1152 := by
  have sub : c1152bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1152bounds.Sublist Caps109u1.bounds)
  exact c1152tree.paid (domain := p109.wheel) (blocks := c1152bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1152 (by decide +kernel)
def c1215bounds : List (ℕ × ℕ) := [(12,4),(13,5),(14,5)]
def c1215tree : CapTree := (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf (.slab .leaf .leaf)))) (.cut .leaf (.slab .leaf .leaf))) (.slab .leaf (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)))
theorem c1215 : PaidIndex 31 1215 := by
  have sub : c1215bounds ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : c1215bounds.Sublist Caps109u1.bounds)
  exact c1215tree.paid (domain := p109.wheel) (blocks := c1215bounds) (fun c h => Caps109u1.sound c (sub h)) 31 1215 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 31 j } := [⟨1134, c1134⟩,⟨1135, c1135⟩,⟨1136, c1136⟩,⟨1137, c1137⟩,⟨1138, c1138⟩,⟨1139, c1139⟩,⟨1140, c1140⟩,⟨1141, c1141⟩,⟨1142, c1142⟩,⟨1143, c1143⟩,⟨1144, c1144⟩,⟨1145, c1145⟩,⟨1146, c1146⟩,⟨1147, c1147⟩,⟨1148, c1148⟩,⟨1149, c1149⟩,⟨1150, c1150⟩,⟨1151, c1151⟩,⟨1152, c1152⟩,⟨1215, c1215⟩]
def batch : PaidBatch 31 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 20 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow31Part08

namespace LegendreP2.Proofs.H25.Wheel31
def batch : PaidBatch 31 := LayerRow31.batch |>.merge WheelTables.WheelRow31Part00.batch |>.merge WheelTables.WheelRow31Part01.batch |>.merge WheelTables.WheelRow31Part02.batch |>.merge WheelTables.WheelRow31Part03.batch |>.merge WheelTables.WheelRow31Part04.batch |>.merge WheelTables.WheelRow31Part05.batch |>.merge WheelTables.WheelRow31Part06.batch |>.merge WheelTables.WheelRow31Part07.batch |>.merge WheelTables.WheelRow31Part08.batch
def slots : List ℕ := [942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1215, 1216, 1217, 1218, 1226, 1227, 1228, 1229, 1230, 1237, 1238, 1239, 1240]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 31 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 224 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel31
