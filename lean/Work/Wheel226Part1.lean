import CapsGroup109
import CapsGroup113
import CapsGroup127
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w65_3 := job226_65.block.steps[3]
private def w65_3_bounds : List (ℕ × ℕ) := [(5912,935),(5966,942),(6019,950),(6060,956),(6102,963),(6136,966),(6182,971),(6250,980),(6312,991),(6346,996),(6414,1005),(6480,1017),(6518,1022),(6570,1031)]
theorem w65_3_paid : PrimeHeightJob Block16.row job226_65 w65_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w65_3_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w65_3_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w65_4 := job226_65.block.steps[4]
private def w65_4_bounds : List (ℕ × ℕ) := [(5708,903),(5738,910),(5766,915),(5806,920),(5856,925),(5880,929),(5910,934),(5944,937),(5976,944),(6006,948),(6045,954),(6092,960),(6114,964),(6152,968),(6172,969),(6246,979),(6308,990),(6336,994)]
theorem w65_4_paid : PrimeHeightJob Block16.row job226_65 w65_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w65_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w65_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w65_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w66_0 := job226_66.block.steps[0]
private def w66_0_bounds : List (ℕ × ℕ) := [(5710,903),(5748,911),(5790,917),(5820,923),(5868,927),(5900,933),(5944,937),(5976,944),(6006,948),(6026,952),(6054,955),(6098,962)]
theorem w66_0_paid : PrimeHeightJob Block16.row job226_66 w66_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w66_0_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w66_1 := job226_66.block.steps[1]
private def w66_1_bounds : List (ℕ × ℕ) := [(5472,873),(5502,876),(5556,881),(5616,889),(5682,899),(5698,902),(5732,908),(5762,913),(5790,917),(5820,923),(5868,927),(5900,933),(5952,939),(5958,940),(6006,948),(6054,955),(6114,964)]
theorem w66_1_paid : PrimeHeightJob Block16.row job226_66 w66_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w66_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w66_2 := job226_66.block.steps[2]
private def w66_2_bounds : List (ℕ × ℕ) := [(5292,847),(5324,852),(5364,857),(5420,864),(5472,873),(5496,875),(5556,881),(5616,889),(5652,895),(5686,900),(5737,910),(5756,912),(5820,923),(5900,933)]
theorem w66_2_paid : PrimeHeightJob Block16.row job226_66 w66_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w66_2_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w66_3 := job226_66.block.steps[3]
private def w66_3_bounds : List (ℕ × ℕ) := [(5102,818),(5130,823),(5161,828),(5192,833),(5238,838),(5282,845),(5300,849),(5324,852),(5348,855),(5366,859),(5396,862),(5426,866),(5432,867),(5472,873),(5502,876),(5544,879),(5622,891),(5710,903)]
theorem w66_3_paid : PrimeHeightJob Block16.row job226_66 w66_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_3_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w66_3_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w66_4 := job226_66.block.steps[4]
private def w66_4_bounds : List (ℕ × ℕ) := [(4908,791),(4946,795),(4972,801),(5004,805),(5040,810),(5082,816),(5112,819),(5130,823),(5136,824),(5161,828),(5186,831),(5190,832),(5234,837),(5258,840),(5268,843),(5300,849),(5348,855),(5396,862),(5462,870)]
theorem w66_4_paid : PrimeHeightJob Block16.row job226_66 w66_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_4_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w66_4_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w66_5 := job226_66.block.steps[5]
private def w66_5_bounds : List (ℕ × ℕ) := [(4846,782),(4878,785),(4903,790),(4944,794),(4974,801),(5000,805),(5026,808),(5040,810),(5066,813),(5082,816),(5090,817),(5124,821),(5138,825),(5176,828),(5222,835),(5266,842)]
theorem w66_5_paid : PrimeHeightJob Block16.row job226_66 w66_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w66_5_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w66_5_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w66_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w67_0 := job226_67.block.steps[0]
private def w67_0_bounds : List (ℕ × ℕ) := [(4734,765),(4746,768),(4772,770),(4800,775),(4806,777),(4822,779),(4838,780),(4860,783),(4878,785),(4892,787),(4900,789),(4924,792),(4944,794),(4950,796),(4958,798),(4960,799),(4970,800),(4980,802),(4984,803),(4996,804),(5010,806),(5012,807),(5026,808),(5040,810),(5042,811),(5066,813),(5072,815),(5090,817),(5118,820),(5124,821),(5138,825),(5180,829),(5222,835)]
theorem w67_0_paid : PrimeHeightJob Block16.row job226_67 w67_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w67_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w67_0_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.slab .leaf (.cut .leaf .leaf)) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w67_1 := job226_67.block.steps[1]
private def w67_1_bounds : List (ℕ × ℕ) := [(4552,737),(4580,740),(4622,744),(4643,750),(4670,755),(4712,759),(4728,764),(4740,766),(4742,767),(4772,770),(4790,773),(4802,776),(4806,777),(4838,780),(4878,785),(4890,786),(4903,790),(4908,791),(4924,792),(4944,794),(4950,796),(4960,799),(4970,800),(4984,803),(4996,804),(5000,805),(5032,809),(5068,814)]
theorem w67_1_paid : PrimeHeightJob Block16.row job226_67 w67_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w67_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w67_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w67_2 := job226_67.block.steps[2]
private def w67_2_bounds : List (ℕ × ℕ) := [(4400,714),(4427,717),(4436,720),(4442,723),(4452,724),(4470,726),(4494,728),(4508,732),(4512,733),(4542,735),(4552,737),(4570,739),(4580,740),(4606,742),(4622,744),(4628,746),(4632,747),(4643,750),(4646,752),(4652,753),(4656,754),(4670,755),(4686,756),(4696,758),(4712,759),(4714,760),(4720,763),(4734,765),(4742,767),(4746,768),(4754,769),(4772,770),(4790,773),(4800,775),(4802,776),(4806,777),(4822,779),(4838,780),(4846,782),(4860,783),(4866,784),(4892,787)]
theorem w67_2_paid : PrimeHeightJob Block16.row job226_67 w67_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w67_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w67_2_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf (.slab .leaf .leaf))) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w67_3 := job226_67.block.steps[3]
private def w67_3_bounds : List (ℕ × ℕ) := [(4246,690),(4298,695),(4340,703),(4380,710),(4386,712),(4412,715),(4427,717),(4430,719),(4436,720),(4442,723),(4452,724),(4458,725),(4470,726),(4494,728),(4508,732),(4536,734),(4542,735),(4570,739),(4622,744),(4652,753),(4696,758),(4734,765)]
theorem w67_3_paid : PrimeHeightJob Block16.row job226_67 w67_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w67_3_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w67_3_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w67_4 := job226_67.block.steps[4]
private def w67_4_bounds : List (ℕ × ℕ) := [(4142,675),(4170,679),(4202,683),(4230,687),(4254,692),(4308,697),(4330,701),(4356,706),(4382,711),(4396,713),(4412,715),(4436,720),(4452,724),(4470,726),(4496,729),(4512,733),(4548,736)]
theorem w67_4_paid : PrimeHeightJob Block16.row job226_67 w67_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w67_4_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w67_4_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w67_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w68_0 := job226_68.block.steps[0]
private def w68_0_bounds : List (ℕ × ℕ) := [(4082,668),(4104,670),(4126,674),(4160,677),(4164,678),(4200,682),(4202,683),(4230,687),(4238,688),(4246,690),(4254,692),(4276,694),(4308,697),(4340,703),(4366,708),(4386,712),(4412,715),(4436,720)]
theorem w68_0_paid : PrimeHeightJob Block16.row job226_68 w68_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w68_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w68_0_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.slab .leaf .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w68_1 := job226_68.block.steps[1]
private def w68_1_bounds : List (ℕ × ℕ) := [(3946,644),(3972,649),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708)]
theorem w68_1_paid : PrimeHeightJob Block16.row job226_68 w68_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w68_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w68_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w68_2 := job226_68.block.steps[2]
private def w68_2_bounds : List (ℕ × ℕ) := [(3792,622),(3804,624),(3820,626),(3841,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692)]
theorem w68_2_paid : PrimeHeightJob Block16.row job226_68 w68_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w68_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w68_2_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w68_3 := job226_68.block.steps[3]
private def w68_3_bounds : List (ℕ × ℕ) := [(3666,603),(3680,606),(3704,609),(3736,613),(3780,618),(3786,620),(3796,623),(3812,625),(3840,628),(3872,631),(3878,632),(3916,639),(3924,641),(3960,645),(3995,652),(4026,658),(4052,663),(4074,667)]
theorem w68_3_paid : PrimeHeightJob Block16.row job226_68 w68_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w68_3_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w68_3_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w68_4 := job226_68.block.steps[4]
private def w68_4_bounds : List (ℕ × ℕ) := [(3526,583),(3542,585),(3552,587),(3558,588),(3572,590),(3578,592),(3586,593),(3618,595),(3648,600),(3656,601),(3668,604),(3680,606),(3689,608),(3704,609),(3716,612),(3744,614),(3752,616),(3780,618),(3786,620),(3796,623),(3834,627),(3882,633),(3924,641)]
theorem w68_4_paid : PrimeHeightJob Block16.row job226_68 w68_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w68_4_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w68_4_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w68_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w69_0 := job226_69.block.steps[0]
private def w69_0_bounds : List (ℕ × ℕ) := [(3518,581),(3526,583),(3542,585),(3552,587),(3558,588),(3572,590),(3578,592),(3586,593),(3618,595),(3648,600),(3660,602),(3668,604),(3680,606),(3700,608),(3714,611),(3736,613),(3766,617),(3792,622)]
theorem w69_0_paid : PrimeHeightJob Block16.row job226_69 w69_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w69_0_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w69_1 := job226_69.block.steps[1]
private def w69_1_bounds : List (ℕ × ℕ) := [(3394,564),(3410,566),(3428,569),(3446,572),(3462,575),(3504,577),(3518,581),(3532,584),(3546,586),(3558,588),(3576,591),(3586,593),(3612,594),(3632,598),(3648,600),(3680,606),(3714,611),(3766,617)]
theorem w69_1_paid : PrimeHeightJob Block16.row job226_69 w69_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w69_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w69_2 := job226_69.block.steps[2]
private def w69_2_bounds : List (ℕ × ℕ) := [(3282,546),(3320,550),(3342,555),(3347,556),(3354,559),(3360,560),(3372,561),(3389,563),(3394,564),(3410,566),(3416,567),(3428,569),(3444,571),(3446,572),(3458,574),(3500,576),(3504,577),(3520,582),(3526,583),(3542,585),(3566,589),(3572,590),(3586,593),(3618,595),(3656,601)]
theorem w69_2_paid : PrimeHeightJob Block16.row job226_69 w69_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w69_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.cut .leaf .leaf) (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w69_3 := job226_69.block.steps[3]
private def w69_3_bounds : List (ℕ × ℕ) := [(3156,527),(3162,529),(3170,530),(3182,532),(3204,534),(3216,537),(3236,539),(3264,543),(3278,545),(3288,547),(3312,549),(3324,551),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3400,565),(3410,566),(3428,569),(3446,572),(3462,575),(3510,578)]
theorem w69_3_paid : PrimeHeightJob Block16.row job226_69 w69_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_3_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w69_3_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w69_4 := job226_69.block.steps[4]
private def w69_4_bounds : List (ℕ × ℕ) := [(3056,509),(3084,512),(3116,518),(3140,523),(3152,526),(3158,528),(3162,529),(3170,530),(3180,531),(3186,533),(3204,534),(3212,536),(3216,537),(3222,538),(3236,539),(3246,541),(3260,542),(3278,545),(3288,547),(3290,548),(3320,550),(3324,551),(3342,555),(3354,559),(3372,561)]
theorem w69_4_paid : PrimeHeightJob Block16.row job226_69 w69_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_4_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w69_4_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w69_5 := job226_69.block.steps[5]
private def w69_5_bounds : List (ℕ × ℕ) := [(3014,504),(3034,506),(3056,509),(3086,513),(3116,518),(3131,520),(3140,523),(3150,524),(3158,528),(3162,529),(3170,530),(3178,531),(3182,532),(3186,533),(3204,534),(3210,535),(3212,536),(3216,537),(3222,538),(3236,539),(3246,541)]
theorem w69_5_paid : PrimeHeightJob Block16.row job226_69 w69_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w69_5_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w69_5_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) .leaf) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w69_5_paid
end ClosedCusp.WheelCells
