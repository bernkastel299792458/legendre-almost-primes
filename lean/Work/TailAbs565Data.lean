import TailWheel565
namespace K1Tail
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

noncomputable section
namespace AllAbs565
def s171_0 : AbelStep := {job565_171.block.steps[0]'(by decide +kernel) with height:=(383501663/200000000:ℚ)}
def s171_1 : AbelStep := {job565_171.block.steps[1]'(by decide +kernel) with height:=(1905693951/1000000000:ℚ)}
def s171_2 : AbelStep := {job565_171.block.steps[2]'(by decide +kernel) with height:=(1891910511/1000000000:ℚ)}
def s171_3 : AbelStep := {job565_171.block.steps[3]'(by decide +kernel) with height:=(1878127137/1000000000:ℚ)}
def s171_4 : AbelStep := {job565_171.block.steps[4]'(by decide +kernel) with height:=(932171919/500000000:ℚ)}
def s171_5 : AbelStep := {job565_171.block.steps[5]'(by decide +kernel) with height:=(1850560243/1000000000:ℚ)}
def job171 : BlockJob := {job565_171 with block:={job565_171.block with steps:=[s171_0, s171_1, s171_2, s171_3, s171_4, s171_5]}}
def s172_0 : AbelStep := {job565_172.block.steps[0]'(by decide +kernel) with height:=(921834323/500000000:ℚ)}
def s172_1 : AbelStep := {job565_172.block.steps[1]'(by decide +kernel) with height:=(1836777507/1000000000:ℚ)}
def s172_2 : AbelStep := {job565_172.block.steps[2]'(by decide +kernel) with height:=(1822994501/1000000000:ℚ)}
def s172_3 : AbelStep := {job565_172.block.steps[3]'(by decide +kernel) with height:=(1809211621/1000000000:ℚ)}
def s172_4 : AbelStep := {job565_172.block.steps[4]'(by decide +kernel) with height:=(359085777/200000000:ℚ)}
def s172_5 : AbelStep := {job565_172.block.steps[5]'(by decide +kernel) with height:=(1781646097/1000000000:ℚ)}
def job172 : BlockJob := {job565_172 with block:={job565_172.block with steps:=[s172_0, s172_1, s172_2, s172_3, s172_4, s172_5]}}
def s173_0 : AbelStep := {job565_173.block.steps[0]'(by decide +kernel) with height:=(353966291/200000000:ℚ)}
def s173_1 : AbelStep := {job565_173.block.steps[1]'(by decide +kernel) with height:=(1767863923/1000000000:ℚ)}
def s173_2 : AbelStep := {job565_173.block.steps[2]'(by decide +kernel) with height:=(877040873/500000000:ℚ)}
def s173_3 : AbelStep := {job565_173.block.steps[3]'(by decide +kernel) with height:=(174029981/100000000:ℚ)}
def s173_4 : AbelStep := {job565_173.block.steps[4]'(by decide +kernel) with height:=(1726518147/1000000000:ℚ)}
def s173_5 : AbelStep := {job565_173.block.steps[5]'(by decide +kernel) with height:=(342547359/200000000:ℚ)}
def s173_6 : AbelStep := {job565_173.block.steps[6]'(by decide +kernel) with height:=(849476669/500000000:ℚ)}
def job173 : BlockJob := {job565_173 with block:={job565_173.block with steps:=[s173_0, s173_1, s173_2, s173_3, s173_4, s173_5, s173_6]}}
def s174_0 : AbelStep := {job565_174.block.steps[0]'(by decide +kernel) with height:=(84800103/50000000:ℚ)}
def s174_1 : AbelStep := {job565_174.block.steps[1]'(by decide +kernel) with height:=(842587601/500000000:ℚ)}
def s174_2 : AbelStep := {job565_174.block.steps[2]'(by decide +kernel) with height:=(208924383/125000000:ℚ)}
def s174_3 : AbelStep := {job565_174.block.steps[3]'(by decide +kernel) with height:=(1657615447/1000000000:ℚ)}
def s174_4 : AbelStep := {job565_174.block.steps[4]'(by decide +kernel) with height:=(821918211/500000000:ℚ)}
def s174_5 : AbelStep := {job565_174.block.steps[5]'(by decide +kernel) with height:=(1630055443/1000000000:ℚ)}
def job174 : BlockJob := {job565_174 with block:={job565_174.block with steps:=[s174_0, s174_1, s174_2, s174_3, s174_4, s174_5]}}
def s175_0 : AbelStep := {job565_175.block.steps[0]'(by decide +kernel) with height:=(1622181327/1000000000:ℚ)}
def s175_1 : AbelStep := {job565_175.block.steps[1]'(by decide +kernel) with height:=(404070121/250000000:ℚ)}
def s175_2 : AbelStep := {job565_175.block.steps[2]'(by decide +kernel) with height:=(200312971/125000000:ℚ)}
def s175_3 : AbelStep := {job565_175.block.steps[3]'(by decide +kernel) with height:=(1588728041/1000000000:ℚ)}
def s175_4 : AbelStep := {job565_175.block.steps[4]'(by decide +kernel) with height:=(1574953439/1000000000:ℚ)}
def s175_5 : AbelStep := {job565_175.block.steps[5]'(by decide +kernel) with height:=(1561179257/1000000000:ℚ)}
def job175 : BlockJob := {job565_175 with block:={job565_175.block with steps:=[s175_0, s175_1, s175_2, s175_3, s175_4, s175_5]}}
def s176_0 : AbelStep := {job565_176.block.steps[0]'(by decide +kernel) with height:=(1548380049/1000000000:ℚ)}
def s176_1 : AbelStep := {job565_176.block.steps[1]'(by decide +kernel) with height:=(1547408241/1000000000:ℚ)}
def s176_2 : AbelStep := {job565_176.block.steps[2]'(by decide +kernel) with height:=(766819009/500000000:ℚ)}
def s176_3 : AbelStep := {job565_176.block.steps[3]'(by decide +kernel) with height:=(151986967/100000000:ℚ)}
def s176_4 : AbelStep := {job565_176.block.steps[4]'(by decide +kernel) with height:=(376525863/250000000:ℚ)}
def s176_5 : AbelStep := {job565_176.block.steps[5]'(by decide +kernel) with height:=(1492339653/1000000000:ℚ)}
def s176_6 : AbelStep := {job565_176.block.steps[6]'(by decide +kernel) with height:=(1478560833/1000000000:ℚ)}
def job176 : BlockJob := {job565_176 with block:={job565_176.block with steps:=[s176_0, s176_1, s176_2, s176_3, s176_4, s176_5, s176_6]}}
def s177_0 : AbelStep := {job565_177.block.steps[0]'(by decide +kernel) with height:=(368659959/250000000:ℚ)}
def s177_1 : AbelStep := {job565_177.block.steps[1]'(by decide +kernel) with height:=(1464820671/1000000000:ℚ)}
def s177_2 : AbelStep := {job565_177.block.steps[2]'(by decide +kernel) with height:=(362766571/250000000:ℚ)}
def s177_3 : AbelStep := {job565_177.block.steps[3]'(by decide +kernel) with height:=(17966449/12500000:ℚ)}
def s177_4 : AbelStep := {job565_177.block.steps[4]'(by decide +kernel) with height:=(355892531/250000000:ℚ)}
def s177_5 : AbelStep := {job565_177.block.steps[5]'(by decide +kernel) with height:=(1409812213/1000000000:ℚ)}
def job177 : BlockJob := {job565_177 with block:={job565_177.block with steps:=[s177_0, s177_1, s177_2, s177_3, s177_4, s177_5]}}
def s178_0 : AbelStep := {job565_178.block.steps[0]'(by decide +kernel) with height:=(1400966163/1000000000:ℚ)}
def s178_1 : AbelStep := {job565_178.block.steps[1]'(by decide +kernel) with height:=(279218957/200000000:ℚ)}
def s178_2 : AbelStep := {job565_178.block.steps[2]'(by decide +kernel) with height:=(86397921/62500000:ℚ)}
def s178_3 : AbelStep := {job565_178.block.steps[3]'(by decide +kernel) with height:=(273729253/200000000:ℚ)}
def s178_4 : AbelStep := {job565_178.block.steps[4]'(by decide +kernel) with height:=(1354934391/1000000000:ℚ)}
def s178_5 : AbelStep := {job565_178.block.steps[5]'(by decide +kernel) with height:=(335308067/250000000:ℚ)}
def job178 : BlockJob := {job565_178 with block:={job565_178.block with steps:=[s178_0, s178_1, s178_2, s178_3, s178_4, s178_5]}}
def s179_0 : AbelStep := {job565_179.block.steps[0]'(by decide +kernel) with height:=(1327541207/1000000000:ℚ)}
def s179_1 : AbelStep := {job565_179.block.steps[1]'(by decide +kernel) with height:=(1313862689/1000000000:ℚ)}
def s179_2 : AbelStep := {job565_179.block.steps[2]'(by decide +kernel) with height:=(1300198393/1000000000:ℚ)}
def s179_3 : AbelStep := {job565_179.block.steps[3]'(by decide +kernel) with height:=(643275111/500000000:ℚ)}
def s179_4 : AbelStep := {job565_179.block.steps[4]'(by decide +kernel) with height:=(1272920329/1000000000:ℚ)}
def s179_5 : AbelStep := {job565_179.block.steps[5]'(by decide +kernel) with height:=(251837373/200000000:ℚ)}
def job179 : BlockJob := {job565_179 with block:={job565_179.block with steps:=[s179_0, s179_1, s179_2, s179_3, s179_4, s179_5]}}
def s180_0 : AbelStep := {job565_180.block.steps[0]'(by decide +kernel) with height:=(1254382591/1000000000:ℚ)}
def s180_1 : AbelStep := {job565_180.block.steps[1]'(by decide +kernel) with height:=(622862721/500000000:ℚ)}
def s180_2 : AbelStep := {job565_180.block.steps[2]'(by decide +kernel) with height:=(154020791/125000000:ℚ)}
def s180_3 : AbelStep := {job565_180.block.steps[3]'(by decide +kernel) with height:=(609318669/500000000:ℚ)}
def s180_4 : AbelStep := {job565_180.block.steps[4]'(by decide +kernel) with height:=(241028493/200000000:ℚ)}
def s180_5 : AbelStep := {job565_180.block.steps[5]'(by decide +kernel) with height:=(119157959/100000000:ℚ)}
def job180 : BlockJob := {job565_180 with block:={job565_180.block with steps:=[s180_0, s180_1, s180_2, s180_3, s180_4, s180_5]}}
def s181_0 : AbelStep := {job565_181.block.steps[0]'(by decide +kernel) with height:=(1181817723/1000000000:ℚ)}
def s181_1 : AbelStep := {job565_181.block.steps[1]'(by decide +kernel) with height:=(1178273721/1000000000:ℚ)}
def s181_2 : AbelStep := {job565_181.block.steps[2]'(by decide +kernel) with height:=(291227681/250000000:ℚ)}
def s181_3 : AbelStep := {job565_181.block.steps[3]'(by decide +kernel) with height:=(575801877/500000000:ℚ)}
def s181_4 : AbelStep := {job565_181.block.steps[4]'(by decide +kernel) with height:=(569180087/500000000:ℚ)}
def s181_5 : AbelStep := {job565_181.block.steps[5]'(by decide +kernel) with height:=(70324269/62500000:ℚ)}
def s181_6 : AbelStep := {job565_181.block.steps[6]'(by decide +kernel) with height:=(1111391301/1000000000:ℚ)}
def job181 : BlockJob := {job565_181 with block:={job565_181.block with steps:=[s181_0, s181_1, s181_2, s181_3, s181_4, s181_5, s181_6]}}
def s182_0 : AbelStep := {job565_182.block.steps[0]'(by decide +kernel) with height:=(1111107741/1000000000:ℚ)}
def s182_1 : AbelStep := {job565_182.block.steps[1]'(by decide +kernel) with height:=(274774617/250000000:ℚ)}
def s182_2 : AbelStep := {job565_182.block.steps[2]'(by decide +kernel) with height:=(543101533/500000000:ℚ)}
def s182_3 : AbelStep := {job565_182.block.steps[3]'(by decide +kernel) with height:=(42936993/40000000:ℚ)}
def s182_4 : AbelStep := {job565_182.block.steps[4]'(by decide +kernel) with height:=(212155793/200000000:ℚ)}
def s182_5 : AbelStep := {job565_182.block.steps[5]'(by decide +kernel) with height:=(65465653/62500000:ℚ)}
def job182 : BlockJob := {job565_182 with block:={job565_182.block with steps:=[s182_0, s182_1, s182_2, s182_3, s182_4, s182_5]}}
def s183_0 : AbelStep := {job565_183.block.steps[0]'(by decide +kernel) with height:=(260578183/250000000:ℚ)}
def s183_1 : AbelStep := {job565_183.block.steps[1]'(by decide +kernel) with height:=(517977603/500000000:ℚ)}
def s183_2 : AbelStep := {job565_183.block.steps[2]'(by decide +kernel) with height:=(1023818433/1000000000:ℚ)}
def s183_3 : AbelStep := {job565_183.block.steps[3]'(by decide +kernel) with height:=(1011896867/1000000000:ℚ)}
def s183_4 : AbelStep := {job565_183.block.steps[4]'(by decide +kernel) with height:=(200043627/200000000:ℚ)}
def s183_5 : AbelStep := {job565_183.block.steps[5]'(by decide +kernel) with height:=(988218273/1000000000:ℚ)}
def job183 : BlockJob := {job565_183 with block:={job565_183.block with steps:=[s183_0, s183_1, s183_2, s183_3, s183_4, s183_5]}}
def s184_0 : AbelStep := {job565_184.block.steps[0]'(by decide +kernel) with height:=(977754637/1000000000:ℚ)}
def s184_1 : AbelStep := {job565_184.block.steps[1]'(by decide +kernel) with height:=(48885871/50000000:ℚ)}
def s184_2 : AbelStep := {job565_184.block.steps[2]'(by decide +kernel) with height:=(60435609/62500000:ℚ)}
def s184_3 : AbelStep := {job565_184.block.steps[3]'(by decide +kernel) with height:=(191322901/200000000:ℚ)}
def s184_4 : AbelStep := {job565_184.block.steps[4]'(by decide +kernel) with height:=(118337671/125000000:ℚ)}
def s184_5 : AbelStep := {job565_184.block.steps[5]'(by decide +kernel) with height:=(944084751/1000000000:ℚ)}
def s184_6 : AbelStep := {job565_184.block.steps[6]'(by decide +kernel) with height:=(465826903/500000000:ℚ)}
def job184 : BlockJob := {job565_184 with block:={job565_184.block with steps:=[s184_0, s184_1, s184_2, s184_3, s184_4, s184_5, s184_6]}}
def s185_0 : AbelStep := {job565_185.block.steps[0]'(by decide +kernel) with height:=(471286461/500000000:ℚ)}
def s185_1 : AbelStep := {job565_185.block.steps[1]'(by decide +kernel) with height:=(118347313/125000000:ℚ)}
def s185_2 : AbelStep := {job565_185.block.steps[2]'(by decide +kernel) with height:=(95056823/100000000:ℚ)}
def s185_3 : AbelStep := {job565_185.block.steps[3]'(by decide +kernel) with height:=(191245533/200000000:ℚ)}
def s185_4 : AbelStep := {job565_185.block.steps[4]'(by decide +kernel) with height:=(481980751/500000000:ℚ)}
def s185_5 : AbelStep := {job565_185.block.steps[5]'(by decide +kernel) with height:=(240142653/250000000:ℚ)}
def job185 : BlockJob := {job565_185 with block:={job565_185.block with steps:=[s185_0, s185_1, s185_2, s185_3, s185_4, s185_5]}}
def s186_0 : AbelStep := {job565_186.block.steps[0]'(by decide +kernel) with height:=(193155399/200000000:ℚ)}
def s186_1 : AbelStep := {job565_186.block.steps[1]'(by decide +kernel) with height:=(986579617/1000000000:ℚ)}
def s186_2 : AbelStep := {job565_186.block.steps[2]'(by decide +kernel) with height:=(500994003/500000000:ℚ)}
def s186_3 : AbelStep := {job565_186.block.steps[3]'(by decide +kernel) with height:=(102052357/100000000:ℚ)}
def s186_4 : AbelStep := {job565_186.block.steps[4]'(by decide +kernel) with height:=(1037811779/1000000000:ℚ)}
def s186_5 : AbelStep := {job565_186.block.steps[5]'(by decide +kernel) with height:=(205591511/200000000:ℚ)}
def job186 : BlockJob := {job565_186 with block:={job565_186.block with steps:=[s186_0, s186_1, s186_2, s186_3, s186_4, s186_5]}}
def s187_0 : AbelStep := {job565_187.block.steps[0]'(by decide +kernel) with height:=(1011740513/1000000000:ℚ)}
def s187_1 : AbelStep := {job565_187.block.steps[1]'(by decide +kernel) with height:=(1017823651/1000000000:ℚ)}
def s187_2 : AbelStep := {job565_187.block.steps[2]'(by decide +kernel) with height:=(2014679/2000000:ℚ)}
def s187_3 : AbelStep := {job565_187.block.steps[3]'(by decide +kernel) with height:=(498264317/500000000:ℚ)}
def s187_4 : AbelStep := {job565_187.block.steps[4]'(by decide +kernel) with height:=(246347769/250000000:ℚ)}
def s187_5 : AbelStep := {job565_187.block.steps[5]'(by decide +kernel) with height:=(490293737/500000000:ℚ)}
def s187_6 : AbelStep := {job565_187.block.steps[6]'(by decide +kernel) with height:=(962000363/1000000000:ℚ)}
def job187 : BlockJob := {job565_187 with block:={job565_187.block with steps:=[s187_0, s187_1, s187_2, s187_3, s187_4, s187_5, s187_6]}}
def s188_0 : AbelStep := {job565_188.block.steps[0]'(by decide +kernel) with height:=(965638157/1000000000:ℚ)}
def s188_1 : AbelStep := {job565_188.block.steps[1]'(by decide +kernel) with height:=(478831561/500000000:ℚ)}
def s188_2 : AbelStep := {job565_188.block.steps[2]'(by decide +kernel) with height:=(945054131/1000000000:ℚ)}
def s188_3 : AbelStep := {job565_188.block.steps[3]'(by decide +kernel) with height:=(932118523/1000000000:ℚ)}
def s188_4 : AbelStep := {job565_188.block.steps[4]'(by decide +kernel) with height:=(36468317/40000000:ℚ)}
def s188_5 : AbelStep := {job565_188.block.steps[5]'(by decide +kernel) with height:=(55701413/62500000:ℚ)}
def job188 : BlockJob := {job565_188 with block:={job565_188.block with steps:=[s188_0, s188_1, s188_2, s188_3, s188_4, s188_5]}}
def s189_0 : AbelStep := {job565_189.block.steps[0]'(by decide +kernel) with height:=(879540881/1000000000:ℚ)}
def s189_1 : AbelStep := {job565_189.block.steps[1]'(by decide +kernel) with height:=(435472191/500000000:ℚ)}
def s189_2 : AbelStep := {job565_189.block.steps[2]'(by decide +kernel) with height:=(170119137/200000000:ℚ)}
def s189_3 : AbelStep := {job565_189.block.steps[3]'(by decide +kernel) with height:=(415136103/500000000:ℚ)}
def s189_4 : AbelStep := {job565_189.block.steps[4]'(by decide +kernel) with height:=(50623537/62500000:ℚ)}
def s189_5 : AbelStep := {job565_189.block.steps[5]'(by decide +kernel) with height:=(789683643/1000000000:ℚ)}
def job189 : BlockJob := {job565_189 with block:={job565_189.block with steps:=[s189_0, s189_1, s189_2, s189_3, s189_4, s189_5]}}
def s190_0 : AbelStep := {job565_190.block.steps[0]'(by decide +kernel) with height:=(770542729/1000000000:ℚ)}
def s190_1 : AbelStep := {job565_190.block.steps[1]'(by decide +kernel) with height:=(769480717/1000000000:ℚ)}
def s190_2 : AbelStep := {job565_190.block.steps[2]'(by decide +kernel) with height:=(187321737/250000000:ℚ)}
def s190_3 : AbelStep := {job565_190.block.steps[3]'(by decide +kernel) with height:=(364567021/500000000:ℚ)}
def s190_4 : AbelStep := {job565_190.block.steps[4]'(by decide +kernel) with height:=(354512943/500000000:ℚ)}
def s190_5 : AbelStep := {job565_190.block.steps[5]'(by decide +kernel) with height:=(688966621/1000000000:ℚ)}
def s190_6 : AbelStep := {job565_190.block.steps[6]'(by decide +kernel) with height:=(334221109/500000000:ℚ)}
def job190 : BlockJob := {job565_190 with block:={job565_190.block with steps:=[s190_0, s190_1, s190_2, s190_3, s190_4, s190_5, s190_6]}}
def s191_0 : AbelStep := {job565_191.block.steps[0]'(by decide +kernel) with height:=(132606987/200000000:ℚ)}
def s191_1 : AbelStep := {job565_191.block.steps[1]'(by decide +kernel) with height:=(649012547/1000000000:ℚ)}
def s191_2 : AbelStep := {job565_191.block.steps[2]'(by decide +kernel) with height:=(629127169/1000000000:ℚ)}
def s191_3 : AbelStep := {job565_191.block.steps[3]'(by decide +kernel) with height:=(609309477/1000000000:ℚ)}
def s191_4 : AbelStep := {job565_191.block.steps[4]'(by decide +kernel) with height:=(117912909/200000000:ℚ)}
def s191_5 : AbelStep := {job565_191.block.steps[5]'(by decide +kernel) with height:=(113890029/200000000:ℚ)}
def job191 : BlockJob := {job565_191 with block:={job565_191.block with steps:=[s191_0, s191_1, s191_2, s191_3, s191_4, s191_5]}}
def s192_0 : AbelStep := {job565_192.block.steps[0]'(by decide +kernel) with height:=(22258211/40000000:ℚ)}
def s192_1 : AbelStep := {job565_192.block.steps[1]'(by decide +kernel) with height:=(2201253/4000000:ℚ)}
def s192_2 : AbelStep := {job565_192.block.steps[2]'(by decide +kernel) with height:=(265408341/500000000:ℚ)}
def s192_3 : AbelStep := {job565_192.block.steps[3]'(by decide +kernel) with height:=(255706077/500000000:ℚ)}
def s192_4 : AbelStep := {job565_192.block.steps[4]'(by decide +kernel) with height:=(98420687/200000000:ℚ)}
def s192_5 : AbelStep := {job565_192.block.steps[5]'(by decide +kernel) with height:=(2364467/5000000:ℚ)}
def job192 : BlockJob := {job565_192 with block:={job565_192.block with steps:=[s192_0, s192_1, s192_2, s192_3, s192_4, s192_5]}}
def s193_0 : AbelStep := {job565_193.block.steps[0]'(by decide +kernel) with height:=(18151347/40000000:ℚ)}
def s193_1 : AbelStep := {job565_193.block.steps[1]'(by decide +kernel) with height:=(434774207/1000000000:ℚ)}
def s193_2 : AbelStep := {job565_193.block.steps[2]'(by decide +kernel) with height:=(415862737/1000000000:ℚ)}
def s193_3 : AbelStep := {job565_193.block.steps[3]'(by decide +kernel) with height:=(397044139/1000000000:ℚ)}
def s193_4 : AbelStep := {job565_193.block.steps[4]'(by decide +kernel) with height:=(37830963/100000000:ℚ)}
def s193_5 : AbelStep := {job565_193.block.steps[5]'(by decide +kernel) with height:=(357498017/1000000000:ℚ)}
def job193 : BlockJob := {job565_193 with block:={job565_193.block with steps:=[s193_0, s193_1, s193_2, s193_3, s193_4, s193_5]}}
def s194_0 : AbelStep := {job565_194.block.steps[0]'(by decide +kernel) with height:=(43967971/125000000:ℚ)}
def s194_1 : AbelStep := {job565_194.block.steps[1]'(by decide +kernel) with height:=(341033411/1000000000:ℚ)}
def s194_2 : AbelStep := {job565_194.block.steps[2]'(by decide +kernel) with height:=(322446021/1000000000:ℚ)}
def s194_3 : AbelStep := {job565_194.block.steps[3]'(by decide +kernel) with height:=(303506553/1000000000:ℚ)}
def s194_4 : AbelStep := {job565_194.block.steps[4]'(by decide +kernel) with height:=(8878567/31250000:ℚ)}
def s194_5 : AbelStep := {job565_194.block.steps[5]'(by decide +kernel) with height:=(263258747/1000000000:ℚ)}
def job194 : BlockJob := {job565_194 with block:={job565_194.block with steps:=[s194_0, s194_1, s194_2, s194_3, s194_4, s194_5]}}
def s195_0 : AbelStep := {job565_195.block.steps[0]'(by decide +kernel) with height:=(123849989/500000000:ℚ)}
def s195_1 : AbelStep := {job565_195.block.steps[1]'(by decide +kernel) with height:=(123222573/500000000:ℚ)}
def s195_2 : AbelStep := {job565_195.block.steps[2]'(by decide +kernel) with height:=(28475047/125000000:ℚ)}
def s195_3 : AbelStep := {job565_195.block.steps[3]'(by decide +kernel) with height:=(41348419/200000000:ℚ)}
def s195_4 : AbelStep := {job565_195.block.steps[4]'(by decide +kernel) with height:=(144399/781250:ℚ)}
def s195_5 : AbelStep := {job565_195.block.steps[5]'(by decide +kernel) with height:=(32412623/200000000:ℚ)}
def s195_6 : AbelStep := {job565_195.block.steps[6]'(by decide +kernel) with height:=(5537439/40000000:ℚ)}
def s195_7 : AbelStep := {job565_195.block.steps[7]'(by decide +kernel) with height:=(114122317/1000000000:ℚ)}
def s195_8 : AbelStep := {job565_195.block.steps[8]'(by decide +kernel) with height:=(17589111/200000000:ℚ)}
def s195_9 : AbelStep := {job565_195.block.steps[9]'(by decide +kernel) with height:=(61031447/1000000000:ℚ)}
def s195_10 : AbelStep := {job565_195.block.steps[10]'(by decide +kernel) with height:=(17015561/500000000:ℚ)}
def s195_11 : AbelStep := {job565_195.block.steps[11]'(by decide +kernel) with height:=(1382333/200000000:ℚ)}
def job195 : BlockJob := {job565_195 with block:={job565_195.block with steps:=[s195_0, s195_1, s195_2, s195_3, s195_4, s195_5, s195_6, s195_7, s195_8, s195_9, s195_10, s195_11]}}
def plan : OuterPlan := {plan565 with jobs:=[job565_0, job565_1, job565_2, job565_3, job565_4, job565_5, job565_6, job565_7, job565_8, job565_9, job565_10, job565_11, job565_12, job565_13, job565_14, job565_15, job565_16, job565_17, job565_18, job565_19, job565_20, job565_21, job565_22, job565_23, job565_24, job565_25, job565_26, job565_27, job565_28, job565_29, job565_30, job565_31, job565_32, job565_33, job565_34, job565_35, job565_36, job565_37, job565_38, job565_39, job565_40, job565_41, job565_42, job565_43, job565_44, job565_45, job565_46, job565_47, job565_48, job565_49, job565_50, job565_51, job565_52, job565_53, job565_54, job565_55, job565_56, job565_57, job565_58, job565_59, job565_60, job565_61, job565_62, job565_63, job565_64, job565_65, job565_66, job565_67, job565_68, job565_69, job565_70, job565_71, job565_72, job565_73, job565_74, job565_75, job565_76, job565_77, job565_78, job565_79, job565_80, job565_81, job565_82, job565_83, job565_84, job565_85, job565_86, job565_87, job565_88, job565_89, job565_90, job565_91, job565_92, job565_93, job565_94, job565_95, job565_96, job565_97, job565_98, job565_99, job565_100, job565_101, job565_102, job565_103, job565_104, job565_105, job565_106, job565_107, job565_108, job565_109, job565_110, job565_111, job565_112, job565_113, job565_114, job565_115, job565_116, job565_117, job565_118, job565_119, job565_120, job565_121, job565_122, job565_123, job565_124, job565_125, job565_126, job565_127, job565_128, job565_129, job565_130, job565_131, job565_132, job565_133, job565_134, job565_135, job565_136, job565_137, job565_138, job565_139, job565_140, job565_141, job565_142, job565_143, job565_144, job565_145, job565_146, job565_147, job565_148, job565_149, job565_150, job565_151, job565_152, job565_153, job565_154, job565_155, job565_156, job565_157, job565_158, job565_159, job565_160, job565_161, job565_162, job565_163, job565_164, job565_165, job565_166, job565_167, job565_168, job565_169, job565_170, job171, job172, job173, job174, job175, job176, job177, job178, job179, job180, job181, job182, job183, job184, job185, job186, job187, job188, job189, job190, job191, job192, job193, job194, job195]}
def slots : List ℕ := [171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195]
theorem checked : plan.check r565=true := by decide +kernel
theorem saving : (1/10000:ℚ) ≤ plan565.receipt.amount-plan.receipt.amount := by decide +kernel
theorem absolute_only : ((List.range plan.jobs.length).filter fun j => (plan.jobs[j]?).any (fun b => b.model.matches .absoluteSquare && (b.block.method==.absoluteSquare)))=slots := by decide +kernel
#print axioms checked
end AllAbs565
end
end K1Tail
