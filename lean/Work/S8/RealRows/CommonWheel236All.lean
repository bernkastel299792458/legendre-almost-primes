import RowWheel
import S8.RealRows.ActualS8Row236
import Caps67u1
import CapsGroup113
import CapsGroup127
import CapsGroup97
import S8.RealRows.Remainder
import CapsGroup109
namespace ClosedCusp.HighWheel.CommonWheel236At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ84K4 : List (ℕ×ℕ) := [(5880,929),(5900,933),(5948,938),(5970,943),(5976,944),(5979,947),(6006,948),(6020,950),(6026,952),(6054,955),(6092,960),(6098,962),(6114,964),(6172,969),(6234,979),(6250,980),(6272,983),(6282,987),(6342,995),(6402,1003)]
theorem paidJ84K4 : PrimeHeightJob row job84 (job84.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K4 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ84K4.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K4
def capsJ84K5 : List (ℕ×ℕ) := [(5808,921),(5820,923),(5862,926),(5900,933),(5944,937),(5952,939),(5976,944),(6006,948),(6026,952),(6054,955)]
theorem paidJ84K5 : PrimeHeightJob row job84 (job84.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K5 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ84K5.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K5
def capsJ85K0 : List (ℕ×ℕ) := [(5730,907),(5762,913),(5790,917),(5808,921),(5810,922),(5820,923),(5851,925),(5856,925),(5862,926),(5880,929),(5886,931),(5900,933),(5944,937),(5948,938),(5976,944),(6006,948)]
theorem paidJ85K0 : PrimeHeightJob row job85 (job85.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K0
def capsJ85K1 : List (ℕ×ℕ) := [(5570,883),(5592,885),(5616,889),(5634,892),(5652,895),(5678,898),(5698,902),(5720,905),(5732,908),(5748,911),(5762,913),(5768,916),(5790,917),(5806,920),(5820,923),(5856,925),(5886,931),(5900,933)]
theorem paidJ85K1 : PrimeHeightJob row job85 (job85.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K1
def capsJ85K2 : List (ℕ×ℕ) := [(5296,848),(5312,851),(5344,854),(5348,855),(5366,859),(5376,861),(5396,862),(5402,863),(5426,866),(5432,867),(5462,870),(5466,871),(5472,873),(5496,875),(5502,876),(5534,878),(5544,879),(5556,881),(5562,883),(5612,888),(5616,889),(5622,891),(5652,895),(5670,897),(5698,902),(5702,903),(5732,908),(5756,912)]
theorem paidJ85K2 : PrimeHeightJob row job85 (job85.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K2 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K2
def capsJ85K3 : List (ℕ×ℕ) := [(5026,808),(5040,810),(5056,812),(5068,814),(5082,816),(5112,819),(5130,823),(5142,826),(5161,828),(5186,831),(5222,835),(5258,840),(5292,847),(5328,853),(5364,857),(5420,864),(5466,871)]
theorem paidJ85K3 : PrimeHeightJob row job85 (job85.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K3 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K3
def capsJ85K4 : List (ℕ×ℕ) := [(4924,792),(4950,796),(4958,798),(4970,800),(4980,802),(4984,803),(4996,804),(5010,806),(5012,807),(5026,808),(5032,809),(5040,810),(5042,811),(5056,812),(5068,814),(5072,815),(5082,816),(5102,818),(5112,819),(5130,823),(5136,824),(5150,827),(5184,830),(5190,832)]
theorem paidJ85K4 : PrimeHeightJob row job85 (job85.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K4
def capsJ86K0 : List (ℕ×ℕ) := [(4903,790),(4924,792),(4950,796),(4970,800),(4980,802),(4984,803),(4996,804),(5000,805),(5010,806),(5026,808),(5040,810),(5066,813),(5072,815)]
theorem paidJ86K0 : PrimeHeightJob row job86 (job86.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K0
def capsJ86K4 : List (ℕ×ℕ) := [(4206,684),(4230,687),(4246,690),(4254,692),(4298,695),(4326,700),(4334,702),(4346,705),(4366,708),(4374,709),(4382,711),(4396,713),(4412,715),(4430,719),(4436,720),(4442,723),(4449,724)]
theorem paidJ86K4 : PrimeHeightJob row job86 (job86.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K4
def capsJ86K5 : List (ℕ×ℕ) := [(4164,678),(4170,679),(4200,682),(4206,684),(4208,685),(4230,687),(4238,688),(4246,690),(4254,692),(4276,694),(4277,695),(4302,696),(4304,697),(4326,700),(4334,702),(4340,703)]
theorem paidJ86K5 : PrimeHeightJob row job86 (job86.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K5 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K5.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K5
def capsJ87K1 : List (ℕ×ℕ) := [(3916,639),(3946,644),(3972,649),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4229,687)]
theorem paidJ87K1 : PrimeHeightJob row job87 (job87.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K1
def capsJ87K2 : List (ℕ×ℕ) := [(3704,609),(3714,611),(3736,613),(3766,617),(3780,618),(3792,622),(3796,623),(3812,625),(3820,626),(3840,628),(3872,631),(3878,632),(3916,639),(3960,645),(3995,652),(4016,656)]
theorem paidJ87K2 : PrimeHeightJob row job87 (job87.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K2
end ClosedCusp.HighWheel.CommonWheel236At0

namespace ClosedCusp.HighWheel.CommonWheel236At0
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(84,4),(84,5),(85,0),(85,1),(85,2),(85,3),(85,4),(86,0),(86,4),(86,5),(87,1),(87,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K4
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K5
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K0
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K1
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K2
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K3
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K4
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K0
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K4
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K5
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K1
  subst pair
  have e : job87=b := Option.some.inj jb
  subst b
  change job87.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ87K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At0

namespace ClosedCusp.HighWheel.CommonWheel236At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ88K2 : List (ℕ×ℕ) := [(3170,530),(3180,531),(3182,532),(3186,533),(3204,534),(3212,536),(3216,537),(3222,538),(3236,539),(3246,541),(3260,542),(3276,544),(3278,545),(3282,546),(3288,547),(3290,548),(3312,549),(3320,550),(3324,551),(3342,555),(3346,556),(3347,556),(3348,558),(3354,559),(3359,560),(3360,560),(3372,561),(3376,562),(3394,564),(3400,565),(3416,567),(3438,570),(3444,571)]
theorem paidJ88K2 : PrimeHeightJob row job88 (job88.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K2 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K2
def capsJ88K5 : List (ℕ×ℕ) := [(2986,498),(3000,501),(3010,503),(3024,505),(3034,506),(3048,507),(3054,508),(3066,510),(3072,511),(3086,513),(3108,516)]
theorem paidJ88K5 : PrimeHeightJob row job88 (job88.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K5
def capsJ89K0 : List (ℕ×ℕ) := [(2870,480),(2880,482),(2892,484),(2910,486),(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510)]
theorem paidJ89K0 : PrimeHeightJob row job89 (job89.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K0
def capsJ89K1 : List (ℕ×ℕ) := [(2722,460),(2736,461),(2750,464),(2772,466),(2792,469),(2798,470),(2808,472),(2820,474),(2826,475),(2840,478),(2870,480),(2874,481),(2906,485),(2946,491),(2952,493)]
theorem paidJ89K1 : PrimeHeightJob row job89 (job89.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K1
def capsJ89K2 : List (ℕ×ℕ) := [(2650,450),(2670,451),(2687,455),(2702,457),(2716,459),(2736,461),(2740,462),(2762,465),(2792,469),(2808,472)]
theorem paidJ89K2 : PrimeHeightJob row job89 (job89.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K2 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K2
def capsJ89K3 : List (ℕ×ℕ) := [(2594,439),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2736,461)]
theorem paidJ89K3 : PrimeHeightJob row job89 (job89.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K3
def capsJ89K4 : List (ℕ×ℕ) := [(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2663,451)]
theorem paidJ89K4 : PrimeHeightJob row job89 (job89.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K4
def capsJ89K5 : List (ℕ×ℕ) := [(2342,398),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2531,430)]
theorem paidJ89K5 : PrimeHeightJob row job89 (job89.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K5
def capsJ89K6 : List (ℕ×ℕ) := [(2288,389),(2312,392),(2330,396),(2360,400),(2386,405),(2404,407)]
theorem paidJ89K6 : PrimeHeightJob row job89 (job89.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K6
def capsJ89K7 : List (ℕ×ℕ) := [(2226,381),(2246,383),(2274,387),(2310,391),(2342,398)]
theorem paidJ89K7 : PrimeHeightJob row job89 (job89.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K7 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K7.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K7
def capsJ89K8 : List (ℕ×ℕ) := [(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2283,388)]
theorem paidJ89K8 : PrimeHeightJob row job89 (job89.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K8 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K8.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K8
def capsJ90K0 : List (ℕ×ℕ) := [(2116,364),(2126,366),(2132,367),(2148,369),(2160,371),(2172,373),(2183,375),(2194,377)]
theorem paidJ90K0 : PrimeHeightJob row job90 (job90.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K0
end ClosedCusp.HighWheel.CommonWheel236At12

namespace ClosedCusp.HighWheel.CommonWheel236At12
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(88,2),(88,5),(89,0),(89,1),(89,2),(89,3),(89,4),(89,5),(89,6),(89,7),(89,8),(90,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K2
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K5
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K0
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K1
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K2
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K3
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K4
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K5
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[6]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K6
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[7]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K7
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[8]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K8
  subst pair
  have e : job90=b := Option.some.inj jb
  subst b
  change job90.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ90K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At12

namespace ClosedCusp.HighWheel.CommonWheel236At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ92K1 : List (ℕ×ℕ) := [(1456,253),(1476,257),(1496,261),(1512,264),(1526,265)]
theorem paidJ92K1 : PrimeHeightJob row job92 (job92.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K1
def capsJ92K2 : List (ℕ×ℕ) := [(1412,247),(1436,250),(1456,253),(1476,257)]
theorem paidJ92K2 : PrimeHeightJob row job92 (job92.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K2
def capsJ92K3 : List (ℕ×ℕ) := [(1346,235),(1362,237),(1376,241),(1398,244),(1422,248),(1442,251)]
theorem paidJ92K3 : PrimeHeightJob row job92 (job92.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K3
def capsJ92K4 : List (ℕ×ℕ) := [(1304,228),(1322,231),(1344,234),(1362,237),(1370,240)]
theorem paidJ92K4 : PrimeHeightJob row job92 (job92.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K4
def capsJ93K0 : List (ℕ×ℕ) := [(1278,224),(1302,227),(1328,232)]
theorem paidJ93K0 : PrimeHeightJob row job93 (job93.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K0
def capsJ93K1 : List (ℕ×ℕ) := [(1248,219),(1266,222),(1284,225),(1302,227)]
theorem paidJ93K1 : PrimeHeightJob row job93 (job93.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K1
def capsJ93K2 : List (ℕ×ℕ) := [(1218,214),(1232,217),(1254,220),(1266,222)]
theorem paidJ93K2 : PrimeHeightJob row job93 (job93.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K2
def capsJ93K3 : List (ℕ×ℕ) := [(1148,203),(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1233,218)]
theorem paidJ93K3 : PrimeHeightJob row job93 (job93.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K3
def capsJ93K4 : List (ℕ×ℕ) := [(1098,194),(1110,196),(1122,198),(1130,200),(1136,202),(1148,203),(1164,205),(1172,206)]
theorem paidJ93K4 : PrimeHeightJob row job93 (job93.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K4
def capsJ94K0 : List (ℕ×ℕ) := [(1092,193),(1106,195),(1116,197),(1122,198)]
theorem paidJ94K0 : PrimeHeightJob row job94 (job94.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K0
def capsJ94K1 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1116,197)]
theorem paidJ94K1 : PrimeHeightJob row job94 (job94.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K1
def capsJ94K2 : List (ℕ×ℕ) := [(1036,185),(1046,186),(1056,188),(1070,190),(1084,192)]
theorem paidJ94K2 : PrimeHeightJob row job94 (job94.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K2
end ClosedCusp.HighWheel.CommonWheel236At24

namespace ClosedCusp.HighWheel.CommonWheel236At24
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(92,1),(92,2),(92,3),(92,4),(93,0),(93,1),(93,2),(93,3),(93,4),(94,0),(94,1),(94,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K1
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K2
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K3
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K4
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K0
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K1
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K2
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K3
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K4
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K0
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K1
  subst pair
  have e : job94=b := Option.some.inj jb
  subst b
  change job94.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ94K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At24

namespace ClosedCusp.HighWheel.CommonWheel236At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ94K3 : List (ℕ×ℕ) := [(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1064,189)]
theorem paidJ94K3 : PrimeHeightJob row job94 (job94.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K3
def capsJ94K4 : List (ℕ×ℕ) := [(942,169),(960,171),(980,175),(998,178),(1008,179)]
theorem paidJ94K4 : PrimeHeightJob row job94 (job94.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K4
def capsJ94K5 : List (ℕ×ℕ) := [(936,168),(952,170),(954,171)]
theorem paidJ94K5 : PrimeHeightJob row job94 (job94.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K5
def capsJ95K0 : List (ℕ×ℕ) := [(912,165),(930,166),(952,170)]
theorem paidJ95K0 : PrimeHeightJob row job95 (job95.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K0
def capsJ95K1 : List (ℕ×ℕ) := [(890,161),(900,162),(908,164),(930,166)]
theorem paidJ95K1 : PrimeHeightJob row job95 (job95.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K1
def capsJ95K2 : List (ℕ×ℕ) := [(842,153),(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(908,164)]
theorem paidJ95K2 : PrimeHeightJob row job95 (job95.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K2
def capsJ95K3 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(863,157)]
theorem paidJ95K3 : PrimeHeightJob row job95 (job95.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K3
def capsJ95K4 : List (ℕ×ℕ) := [(792,144),(806,146),(812,148),(818,150)]
theorem paidJ95K4 : PrimeHeightJob row job95 (job95.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K4
def capsJ96K0 : List (ℕ×ℕ) := [(788,143),(800,145),(805,146)]
theorem paidJ96K0 : PrimeHeightJob row job96 (job96.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K0
def capsJ96K1 : List (ℕ×ℕ) := [(768,140),(776,142),(788,143),(800,145)]
theorem paidJ96K1 : PrimeHeightJob row job96 (job96.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K1
def capsJ96K2 : List (ℕ×ℕ) := [(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(784,143)]
theorem paidJ96K2 : PrimeHeightJob row job96 (job96.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K2
def capsJ96K3 : List (ℕ×ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(738,135)]
theorem paidJ96K3 : PrimeHeightJob row job96 (job96.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K3
end ClosedCusp.HighWheel.CommonWheel236At36

namespace ClosedCusp.HighWheel.CommonWheel236At36
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(94,3),(94,4),(94,5),(95,0),(95,1),(95,2),(95,3),(95,4),(96,0),(96,1),(96,2),(96,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K3
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K4
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K5
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K0
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K1
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K2
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K3
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K4
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K0
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K1
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K2
  subst pair
  have e : job96=b := Option.some.inj jb
  subst b
  change job96.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ96K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At36

namespace ClosedCusp.HighWheel.CommonWheel236At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ96K4 : List (ℕ×ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129)]
theorem paidJ96K4 : PrimeHeightJob row job96 (job96.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K4
def capsJ96K5 : List (ℕ×ℕ) := [(662,123),(672,124),(678,125),(680,126),(684,127)]
theorem paidJ96K5 : PrimeHeightJob row job96 (job96.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K5
def capsJ97K0 : List (ℕ×ℕ) := [(656,121),(660,122),(662,123),(672,124),(678,125)]
theorem paidJ97K0 : PrimeHeightJob row job97 (job97.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K0
def capsJ97K1 : List (ℕ×ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(666,124)]
theorem paidJ97K1 : PrimeHeightJob row job97 (job97.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K1
def capsJ97K2 : List (ℕ×ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(634,117)]
theorem paidJ97K2 : PrimeHeightJob row job97 (job97.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K2
def capsJ97K3 : List (ℕ×ℕ) := [(576,108),(586,109),(594,110),(600,112),(604,113)]
theorem paidJ97K3 : PrimeHeightJob row job97 (job97.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K3
def capsJ97K4 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108),(586,109)]
theorem paidJ97K4 : PrimeHeightJob row job97 (job97.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K4
def capsJ98K1 : List (ℕ×ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(571,108)]
theorem paidJ98K1 : PrimeHeightJob row job98 (job98.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K1
def capsJ98K2 : List (ℕ×ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(543,102)]
theorem paidJ98K2 : PrimeHeightJob row job98 (job98.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K2
def capsJ98K3 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97)]
theorem paidJ98K3 : PrimeHeightJob row job98 (job98.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K3
def capsJ98K4 : List (ℕ×ℕ) := [(482,92),(492,93),(503,94)]
theorem paidJ98K4 : PrimeHeightJob row job98 (job98.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K4
def capsJ99K0 : List (ℕ×ℕ) := [(462,88),(470,89),(480,91),(487,93)]
theorem paidJ99K0 : PrimeHeightJob row job99 (job99.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K0
end ClosedCusp.HighWheel.CommonWheel236At48

namespace ClosedCusp.HighWheel.CommonWheel236At48
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(96,4),(96,5),(97,0),(97,1),(97,2),(97,3),(97,4),(98,1),(98,2),(98,3),(98,4),(99,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K4
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K5
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K0
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K1
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K2
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K3
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K4
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K1
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K2
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K3
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K4
  subst pair
  have e : job99=b := Option.some.inj jb
  subst b
  change job99.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ99K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At48

namespace ClosedCusp.HighWheel.CommonWheel236At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ99K1 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ99K1 : PrimeHeightJob row job99 (job99.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K1
def capsJ99K2 : List (ℕ×ℕ) := [(426,81),(432,82),(440,84),(442,85)]
theorem paidJ99K2 : PrimeHeightJob row job99 (job99.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K2
def capsJ99K3 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82)]
theorem paidJ99K3 : PrimeHeightJob row job99 (job99.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K3
def capsJ99K4 : List (ℕ×ℕ) := [(410,78),(420,79)]
theorem paidJ99K4 : PrimeHeightJob row job99 (job99.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K4
def capsJ100K0 : List (ℕ×ℕ) := [(396,76),(398,77),(410,78)]
theorem paidJ100K0 : PrimeHeightJob row job100 (job100.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K0
def capsJ100K1 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ100K1 : PrimeHeightJob row job100 (job100.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K1
def capsJ100K2 : List (ℕ×ℕ) := [(366,70),(372,71),(378,72),(379,73)]
theorem paidJ100K2 : PrimeHeightJob row job100 (job100.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K2
def capsJ100K3 : List (ℕ×ℕ) := [(354,68),(362,69),(366,70),(372,71)]
theorem paidJ100K3 : PrimeHeightJob row job100 (job100.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K3
def capsJ100K4 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(362,69)]
theorem paidJ100K4 : PrimeHeightJob row job100 (job100.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K4
def capsJ101K0 : List (ℕ×ℕ) := [(336,65),(346,66),(349,67)]
theorem paidJ101K0 : PrimeHeightJob row job101 (job101.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K0
def capsJ101K1 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(342,66)]
theorem paidJ101K1 : PrimeHeightJob row job101 (job101.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K1
def capsJ101K2 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(329,64)]
theorem paidJ101K2 : PrimeHeightJob row job101 (job101.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K2
end ClosedCusp.HighWheel.CommonWheel236At60

namespace ClosedCusp.HighWheel.CommonWheel236At60
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(99,1),(99,2),(99,3),(99,4),(100,0),(100,1),(100,2),(100,3),(100,4),(101,0),(101,1),(101,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K1
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K2
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K3
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K4
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K0
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K1
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K2
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K3
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K4
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K0
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K1
  subst pair
  have e : job101=b := Option.some.inj jb
  subst b
  change job101.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ101K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At60

namespace ClosedCusp.HighWheel.CommonWheel236At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ101K3 : List (ℕ×ℕ) := [(304,60),(310,61),(317,62)]
theorem paidJ101K3 : PrimeHeightJob row job101 (job101.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K3
def capsJ101K4 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(309,61)]
theorem paidJ101K4 : PrimeHeightJob row job101 (job101.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K4
def capsJ101K5 : List (ℕ×ℕ) := [(288,57),(296,58)]
theorem paidJ101K5 : PrimeHeightJob row job101 (job101.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K5 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K5.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K5
def capsJ102K0 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(294,58)]
theorem paidJ102K0 : PrimeHeightJob row job102 (job102.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K0
def capsJ102K1 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56)]
theorem paidJ102K1 : PrimeHeightJob row job102 (job102.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K1
def capsJ102K2 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55)]
theorem paidJ102K2 : PrimeHeightJob row job102 (job102.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K2
def capsJ102K3 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(265,53)]
theorem paidJ102K3 : PrimeHeightJob row job102 (job102.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K3
def capsJ103K0 : List (ℕ×ℕ) := [(240,48),(242,49),(246,50),(252,51)]
theorem paidJ103K0 : PrimeHeightJob row job103 (job103.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K0
def capsJ103K1 : List (ℕ×ℕ) := [(230,47),(240,48)]
theorem paidJ103K1 : PrimeHeightJob row job103 (job103.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K1
def capsJ103K2 : List (ℕ×ℕ) := [(230,47),(233,48)]
theorem paidJ103K2 : PrimeHeightJob row job103 (job103.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K2
def capsJ103K3 : List (ℕ×ℕ) := [(216,45),(218,46),(227,47)]
theorem paidJ103K3 : PrimeHeightJob row job103 (job103.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K3
def capsJ103K4 : List (ℕ×ℕ) := [(212,44),(215,45)]
theorem paidJ103K4 : PrimeHeightJob row job103 (job103.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K4
end ClosedCusp.HighWheel.CommonWheel236At72

namespace ClosedCusp.HighWheel.CommonWheel236At72
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(101,3),(101,4),(101,5),(102,0),(102,1),(102,2),(102,3),(103,0),(103,1),(103,2),(103,3),(103,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K3
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K4
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K5
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K0
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K1
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K2
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K3
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K0
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K1
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K2
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K3
  subst pair
  have e : job103=b := Option.some.inj jb
  subst b
  change job103.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ103K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At72

namespace ClosedCusp.HighWheel.CommonWheel236At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ104K0 : List (ℕ×ℕ) := [(210,43)]
theorem paidJ104K0 : PrimeHeightJob row job104 (job104.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K0
def capsJ104K1 : List (ℕ×ℕ) := [(200,42),(205,43)]
theorem paidJ104K1 : PrimeHeightJob row job104 (job104.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K1
def capsJ104K2 : List (ℕ×ℕ) := [(196,41),(200,42)]
theorem paidJ104K2 : PrimeHeightJob row job104 (job104.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K2
def capsJ104K3 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41)]
theorem paidJ104K3 : PrimeHeightJob row job104 (job104.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K3
def capsJ104K4 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39)]
theorem paidJ104K4 : PrimeHeightJob row job104 (job104.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K4
def capsJ105K0 : List (ℕ×ℕ) := [(176,37),(179,38)]
theorem paidJ105K0 : PrimeHeightJob row job105 (job105.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K0
def capsJ105K1 : List (ℕ×ℕ) := [(168,36),(176,37)]
theorem paidJ105K1 : PrimeHeightJob row job105 (job105.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K1
def capsJ105K2 : List (ℕ×ℕ) := [(168,36),(171,37)]
theorem paidJ105K2 : PrimeHeightJob row job105 (job105.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K2
def capsJ105K3 : List (ℕ×ℕ) := [(158,34),(162,35),(167,36)]
theorem paidJ105K3 : PrimeHeightJob row job105 (job105.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K3
def capsJ105K4 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34)]
theorem paidJ105K4 : PrimeHeightJob row job105 (job105.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K4
def capsJ105K5 : List (ℕ×ℕ) := [(151,32)]
theorem paidJ105K5 : PrimeHeightJob row job105 (job105.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K5
def capsJ106K0 : List (ℕ×ℕ) := [(146,31),(150,32)]
theorem paidJ106K0 : PrimeHeightJob row job106 (job106.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K0
end ClosedCusp.HighWheel.CommonWheel236At84

namespace ClosedCusp.HighWheel.CommonWheel236At84
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(104,0),(104,1),(104,2),(104,3),(104,4),(105,0),(105,1),(105,2),(105,3),(105,4),(105,5),(106,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K0
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K1
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K2
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K3
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K4
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K0
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K1
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K2
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K3
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K4
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K5
  subst pair
  have e : job106=b := Option.some.inj jb
  subst b
  change job106.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ106K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At84

namespace ClosedCusp.HighWheel.CommonWheel236At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ106K1 : List (ℕ×ℕ) := [(146,31),(147,32)]
theorem paidJ106K1 : PrimeHeightJob row job106 (job106.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K1
def capsJ106K2 : List (ℕ×ℕ) := [(136,29),(140,30),(143,31)]
theorem paidJ106K2 : PrimeHeightJob row job106 (job106.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K2
def capsJ106K3 : List (ℕ×ℕ) := [(130,28),(136,29)]
theorem paidJ106K3 : PrimeHeightJob row job106 (job106.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K3
def capsJ106K4 : List (ℕ×ℕ) := [(126,27),(130,28)]
theorem paidJ106K4 : PrimeHeightJob row job106 (job106.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K4
def capsJ107K0 : List (ℕ×ℕ) := [(126,27),(127,28)]
theorem paidJ107K0 : PrimeHeightJob row job107 (job107.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K0
def capsJ107K1 : List (ℕ×ℕ) := [(120,26),(126,27)]
theorem paidJ107K1 : PrimeHeightJob row job107 (job107.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K1
def capsJ107K2 : List (ℕ×ℕ) := [(114,25),(120,26),(123,27)]
theorem paidJ107K2 : PrimeHeightJob row job107 (job107.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K2
def capsJ107K3 : List (ℕ×ℕ) := [(110,24),(114,25),(117,26)]
theorem paidJ107K3 : PrimeHeightJob row job107 (job107.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K3
def capsJ107K4 : List (ℕ×ℕ) := [(110,24),(112,25)]
theorem paidJ107K4 : PrimeHeightJob row job107 (job107.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K4
def capsJ107K5 : List (ℕ×ℕ) := [(110,24)]
theorem paidJ107K5 : PrimeHeightJob row job107 (job107.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K5
def capsJ108K0 : List (ℕ×ℕ) := [(110,24)]
theorem paidJ108K0 : PrimeHeightJob row job108 (job108.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K0
def capsJ108K1 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ108K1 : PrimeHeightJob row job108 (job108.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K1
end ClosedCusp.HighWheel.CommonWheel236At96

namespace ClosedCusp.HighWheel.CommonWheel236At96
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(106,1),(106,2),(106,3),(106,4),(107,0),(107,1),(107,2),(107,3),(107,4),(107,5),(108,0),(108,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K1
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K2
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K3
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K4
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K0
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K1
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K2
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K3
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K4
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K5
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K0
  subst pair
  have e : job108=b := Option.some.inj jb
  subst b
  change job108.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ108K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At96

namespace ClosedCusp.HighWheel.CommonWheel236At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row236
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ108K2 : List (ℕ×ℕ) := [(94,22),(100,23)]
theorem paidJ108K2 : PrimeHeightJob row job108 (job108.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K2
def capsJ109K1 : List (ℕ×ℕ) := [(90,21)]
theorem paidJ109K1 : PrimeHeightJob row job109 (job109.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl (.slab .leaf .leaf)
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K1
def capsJ121K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ121K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K3 : PrimeHeightJob row job121 (job121.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K3
def capsJ121K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ122K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ123K3 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ123K3 : PrimeHeightJob row job123 (job123.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K3
def capsJ123K4 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ123K4 : PrimeHeightJob row job123 (job123.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K4
def capsJ124K0 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 237 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
end ClosedCusp.HighWheel.CommonWheel236At108

namespace ClosedCusp.HighWheel.CommonWheel236At108
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(108,2),(109,1),(121,1),(121,2),(121,3),(121,4),(122,0),(123,3),(123,4),(124,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K2
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K1
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K1
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K2
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K3
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K4
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K0
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K3
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K4
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel236At108

namespace ClosedCusp.CommonWheel236All
open LegendreP2.Skeleton ActualS8Row236
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel236At0.indices, HighWheel.CommonWheel236At12.indices, HighWheel.CommonWheel236At24.indices, HighWheel.CommonWheel236At36.indices, HighWheel.CommonWheel236At48.indices, HighWheel.CommonWheel236At60.indices, HighWheel.CommonWheel236At72.indices, HighWheel.CommonWheel236At84.indices, HighWheel.CommonWheel236At96.indices, HighWheel.CommonWheel236At108.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel236At96.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel236At108.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel236All
