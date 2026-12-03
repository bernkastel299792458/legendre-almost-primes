import S8.RealRows.Dyadic236Plan
import S8.RealRows.Bank293Row236Block0
import S8.RealRows.Bank293Row236Block1
import RowWheel
import S9High.Substep
import CapsGroup127
import CapsGroup113
import CapsGroup109
import Caps73u10
import CapsGroup97
import Caps73u4
import Caps67u4
import S8.RealRows.Bank293Row236Block2
import S8.RealRows.CommonWheel236All
import Caps67u1
import S8.RealRows.Dyadic236Wheel80
import S8.RealRows.Dyadic236Wheel120
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s75_0 := job75.block.steps[0]'(by decide +kernel)
theorem s75_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_0 := ClosedCusp.Dyadic236.Wheel.B75S0.paid

def s75_1 := job75.block.steps[1]'(by decide +kernel)
theorem s75_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_1 := ClosedCusp.Dyadic236.Wheel.B75S1.paid

def s75_2 := job75.block.steps[2]'(by decide +kernel)
theorem s75_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_2 := ClosedCusp.Dyadic236.Wheel.B75S2.paid

def s75_3 := job75.block.steps[3]'(by decide +kernel)
theorem s75_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_3 := ClosedCusp.Dyadic236.Wheel.B75S3.paid

def s75_4 := job75.block.steps[4]'(by decide +kernel)
theorem s75_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_4 := ClosedCusp.Dyadic236.Wheel.B75S4.paid

def s75_5 := job75.block.steps[5]'(by decide +kernel)
theorem s75_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_5 := ClosedCusp.Dyadic236.Wheel.B75S5.paid

def s75_6 := job75.block.steps[6]'(by decide +kernel)
theorem s75_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_6 := ClosedCusp.Dyadic236.Wheel.B75S6.paid

def s75_7 := job75.block.steps[7]'(by decide +kernel)
theorem s75_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_7 := ClosedCusp.Dyadic236.Wheel.B75S7.paid

def s75_8 := job75.block.steps[8]'(by decide +kernel)
theorem s75_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_8 := ClosedCusp.Dyadic236.Wheel.B75S8.paid

def s75_9 := job75.block.steps[9]'(by decide +kernel)
theorem s75_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_9 := ClosedCusp.Dyadic236.Wheel.B75S9.paid

def s75_10 := job75.block.steps[10]'(by decide +kernel)
theorem s75_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_10 := ClosedCusp.Dyadic236.Wheel.B75S10.paid

def s75_11 := job75.block.steps[11]'(by decide +kernel)
theorem s75_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_11 := ClosedCusp.Dyadic236.Wheel.B75S11.paid

def s75_12 := job75.block.steps[12]'(by decide +kernel)
theorem s75_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_12 := ClosedCusp.Dyadic236.Wheel.B75S12.paid

def s75_13 := job75.block.steps[13]'(by decide +kernel)
theorem s75_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_13 := ClosedCusp.Dyadic236.Wheel.B75S13.paid

def s75_14 := job75.block.steps[14]'(by decide +kernel)
theorem s75_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_14 := ClosedCusp.Dyadic236.Wheel.B75S14.paid

def s75_15 := job75.block.steps[15]'(by decide +kernel)
theorem s75_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_15 := ClosedCusp.Dyadic236.Wheel.B75S15.paid

def s75_16 := job75.block.steps[16]'(by decide +kernel)
theorem s75_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_16 := ClosedCusp.Dyadic236.Wheel.B75S16.paid

def s75_17 := job75.block.steps[17]'(by decide +kernel)
theorem s75_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_17 := ClosedCusp.Dyadic236.Wheel.B75S17.paid

def s75_18 := job75.block.steps[18]'(by decide +kernel)
theorem s75_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_18 := ClosedCusp.Dyadic236.Wheel.B75S18.paid

theorem paid75 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job75.block.steps, PrimeHeightJob r job75 s := by
  intro s hs
  change s∈[s75_0,s75_1,s75_2,s75_3,s75_4,s75_5,s75_6,s75_7,s75_8,s75_9,s75_10,s75_11,s75_12,s75_13,s75_14,s75_15,s75_16,s75_17,s75_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s75_0_paid pe
  · exact s75_1_paid pe
  · exact s75_2_paid pe
  · exact s75_3_paid pe
  · exact s75_4_paid pe
  · exact s75_5_paid pe
  · exact s75_6_paid pe
  · exact s75_7_paid pe
  · exact s75_8_paid pe
  · exact s75_9_paid pe
  · exact s75_10_paid pe
  · exact s75_11_paid pe
  · exact s75_12_paid pe
  · exact s75_13_paid pe
  · exact s75_14_paid pe
  · exact s75_15_paid pe
  · exact s75_16_paid pe
  · exact s75_17_paid pe
  · exact s75_18_paid pe
#print axioms paid75
def s76_0 := job76.block.steps[0]'(by decide +kernel)
theorem s76_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_0 := ClosedCusp.Dyadic236.Wheel.B76S0.paid

def s76_1 := job76.block.steps[1]'(by decide +kernel)
theorem s76_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_1 := ClosedCusp.Dyadic236.Wheel.B76S1.paid

def s76_2 := job76.block.steps[2]'(by decide +kernel)
theorem s76_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_2 := ClosedCusp.Dyadic236.Wheel.B76S2.paid

def s76_3 := job76.block.steps[3]'(by decide +kernel)
theorem s76_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_3 := ClosedCusp.Dyadic236.Wheel.B76S3.paid

def s76_4 := job76.block.steps[4]'(by decide +kernel)
theorem s76_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_4 := ClosedCusp.Dyadic236.Wheel.B76S4.paid

def s76_5 := job76.block.steps[5]'(by decide +kernel)
theorem s76_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_5 := ClosedCusp.Dyadic236.Wheel.B76S5.paid

def s76_6 := job76.block.steps[6]'(by decide +kernel)
theorem s76_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_6 := ClosedCusp.Dyadic236.Wheel.B76S6.paid

def s76_7 := job76.block.steps[7]'(by decide +kernel)
theorem s76_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_7 := ClosedCusp.Dyadic236.Wheel.B76S7.paid

def s76_8 := job76.block.steps[8]'(by decide +kernel)
theorem s76_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_8 := ClosedCusp.Dyadic236.Wheel.B76S8.paid

def s76_9 := job76.block.steps[9]'(by decide +kernel)
theorem s76_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_9 := ClosedCusp.Dyadic236.Wheel.B76S9.paid

def s76_10 := job76.block.steps[10]'(by decide +kernel)
theorem s76_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_10 := ClosedCusp.Dyadic236.Wheel.B76S10.paid

def s76_11 := job76.block.steps[11]'(by decide +kernel)
theorem s76_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_11 := ClosedCusp.Dyadic236.Wheel.B76S11.paid

def s76_12 := job76.block.steps[12]'(by decide +kernel)
theorem s76_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_12 := ClosedCusp.Dyadic236.Wheel.B76S12.paid

def s76_13 := job76.block.steps[13]'(by decide +kernel)
theorem s76_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_13 := ClosedCusp.Dyadic236.Wheel.B76S13.paid

def s76_14 := job76.block.steps[14]'(by decide +kernel)
theorem s76_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_14 := ClosedCusp.Dyadic236.Wheel.B76S14.paid

def s76_15 := job76.block.steps[15]'(by decide +kernel)
theorem s76_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_15 := ClosedCusp.Dyadic236.Wheel.B76S15.paid

def s76_16 := job76.block.steps[16]'(by decide +kernel)
theorem s76_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_16 := ClosedCusp.Dyadic236.Wheel.B76S16.paid

def s76_17 := job76.block.steps[17]'(by decide +kernel)
theorem s76_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_17 := ClosedCusp.Dyadic236.Wheel.B76S17.paid

theorem paid76 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job76.block.steps, PrimeHeightJob r job76 s := by
  intro s hs
  change s∈[s76_0,s76_1,s76_2,s76_3,s76_4,s76_5,s76_6,s76_7,s76_8,s76_9,s76_10,s76_11,s76_12,s76_13,s76_14,s76_15,s76_16,s76_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s76_0_paid pe
  · exact s76_1_paid pe
  · exact s76_2_paid pe
  · exact s76_3_paid pe
  · exact s76_4_paid pe
  · exact s76_5_paid pe
  · exact s76_6_paid pe
  · exact s76_7_paid pe
  · exact s76_8_paid pe
  · exact s76_9_paid pe
  · exact s76_10_paid pe
  · exact s76_11_paid pe
  · exact s76_12_paid pe
  · exact s76_13_paid pe
  · exact s76_14_paid pe
  · exact s76_15_paid pe
  · exact s76_16_paid pe
  · exact s76_17_paid pe
#print axioms paid76
def s77_0 := job77.block.steps[0]'(by decide +kernel)
theorem s77_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_0 := ClosedCusp.Dyadic236.Wheel.B77S0.paid

def s77_1 := job77.block.steps[1]'(by decide +kernel)
theorem s77_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_1 := ClosedCusp.Dyadic236.Wheel.B77S1.paid

def s77_2 := job77.block.steps[2]'(by decide +kernel)
theorem s77_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_2 := ClosedCusp.Dyadic236.Wheel.B77S2.paid

def s77_3 := job77.block.steps[3]'(by decide +kernel)
theorem s77_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_3 := ClosedCusp.Dyadic236.Wheel.B77S3.paid

def s77_4 := job77.block.steps[4]'(by decide +kernel)
theorem s77_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_4 := ClosedCusp.Dyadic236.Wheel.B77S4.paid

def s77_5 := job77.block.steps[5]'(by decide +kernel)
theorem s77_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_5 := ClosedCusp.Dyadic236.Wheel.B77S5.paid

def s77_6 := job77.block.steps[6]'(by decide +kernel)
def caps77_6 : List (ℕ×ℕ) := [(80550,10768),(83370,11123)]
theorem s77_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_6 := ClosedCusp.Dyadic236.Wheel.B77S6.paid

def s77_7 := job77.block.steps[7]'(by decide +kernel)
def caps77_7 : List (ℕ×ℕ) := [(75900,10196),(76500,10273),(77190,10364),(77655,10415),(78525,10522),(79020,10573),(79890,10694),(80550,10768),(81450,10877)]
theorem s77_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_7 := ClosedCusp.Dyadic236.Wheel.B77S7.paid

def s77_8 := job77.block.steps[8]'(by decide +kernel)
def caps77_8 : List (ℕ×ℕ) := [(72180,9730),(72585,9779),(73080,9850),(73860,9946),(74625,10052),(75450,10154),(75900,10196),(76890,10318),(77655,10415),(78840,10544),(79020,10573)]
theorem s77_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_8 := ClosedCusp.Dyadic236.Wheel.B77S8.paid

def s77_9 := job77.block.steps[9]'(by decide +kernel)
def caps77_9 : List (ℕ×ℕ) := [(68550,9285),(69135,9358),(69690,9426),(70350,9507),(70995,9586),(71880,9687),(72585,9779),(73590,9904),(74625,10052),(75060,10098)]
theorem s77_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_9 := ClosedCusp.Dyadic236.Wheel.B77S9.paid

def s77_10 := job77.block.steps[10]'(by decide +kernel)
def caps77_10 : List (ℕ×ℕ) := [(66855,9071),(67380,9135),(67980,9209),(68550,9285),(69285,9376),(70110,9478),(70995,9586),(71310,9626)]
theorem s77_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_10 := ClosedCusp.Dyadic236.Wheel.B77S10.paid

def s77_11 := job77.block.steps[11]'(by decide +kernel)
def caps77_11 : List (ℕ×ℕ) := [(65070,8856),(65640,8916),(66210,8991),(66855,9071),(67380,9135),(68100,9227),(68700,9308),(69450,9401)]
theorem s77_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_11 := ClosedCusp.Dyadic236.Wheel.B77S11.paid

def s77_12 := job77.block.steps[12]'(by decide +kernel)
def caps77_12 : List (ℕ×ℕ) := [(61785,8428),(62265,8476),(62805,8545),(63300,8620),(63795,8688),(64350,8758),(64890,8834),(65595,8908),(66330,9003),(67035,9094),(67725,9175)]
theorem s77_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_12 := ClosedCusp.Dyadic236.Wheel.B77S12.paid

def s77_13 := job77.block.steps[13]'(by decide +kernel)
def caps77_13 : List (ℕ×ℕ) := [(58650,8038),(58965,8078),(59355,8123),(59715,8169),(60135,8224),(60525,8270),(60960,8327),(61455,8384),(61995,8460),(62670,8539),(63345,8632),(63975,8711),(64290,8752)]
theorem s77_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_13 := ClosedCusp.Dyadic236.Wheel.B77S13.paid

def s77_14 := job77.block.steps[14]'(by decide +kernel)
def caps77_14 : List (ℕ×ℕ) := [(57135,7846),(57375,7873),(57675,7909),(58020,7955),(58425,8006),(58800,8056),(59310,8114),(59775,8181),(60330,8249),(60945,8325),(61080,8339)]
theorem s77_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_14 := ClosedCusp.Dyadic236.Wheel.B77S14.paid

def s77_15 := job77.block.steps[15]'(by decide +kernel)
def caps77_15 : List (ℕ×ℕ) := [(55500,7644),(55695,7670),(55920,7698),(56040,7717),(56310,7744),(56670,7782),(57030,7832),(57435,7879),(57915,7938),(58365,7999),(58905,8066),(59490,8139)]
theorem s77_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_15 := ClosedCusp.Dyadic236.Wheel.B77S15.paid

def s77_16 := job77.block.steps[16]'(by decide +kernel)
def caps77_16 : List (ℕ×ℕ) := [(52890,7306),(53145,7335),(53400,7374),(53625,7404),(53880,7441),(54120,7473),(54450,7512),(54690,7549),(55080,7588),(55470,7640),(55890,7693),(56370,7753),(56910,7816),(57570,7898),(58065,7958)]
theorem s77_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_16 := ClosedCusp.Dyadic236.Wheel.B77S16.paid

def s77_17 := job77.block.steps[17]'(by decide +kernel)
def caps77_17 : List (ℕ×ℕ) := [(51165,7080),(51510,7124),(51900,7172),(52320,7224),(52740,7281),(53190,7345),(53655,7408),(54105,7472),(54615,7535),(55080,7588)]
theorem s77_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_17 := ClosedCusp.Dyadic236.Wheel.B77S17.paid

theorem paid77 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job77.block.steps, PrimeHeightJob r job77 s := by
  intro s hs
  change s∈[s77_0,s77_1,s77_2,s77_3,s77_4,s77_5,s77_6,s77_7,s77_8,s77_9,s77_10,s77_11,s77_12,s77_13,s77_14,s77_15,s77_16,s77_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s77_0_paid pe
  · exact s77_1_paid pe
  · exact s77_2_paid pe
  · exact s77_3_paid pe
  · exact s77_4_paid pe
  · exact s77_5_paid pe
  · exact s77_6_paid pe
  · exact s77_7_paid pe
  · exact s77_8_paid pe
  · exact s77_9_paid pe
  · exact s77_10_paid pe
  · exact s77_11_paid pe
  · exact s77_12_paid pe
  · exact s77_13_paid pe
  · exact s77_14_paid pe
  · exact s77_15_paid pe
  · exact s77_16_paid pe
  · exact s77_17_paid pe
#print axioms paid77
def s78_0 := job78.block.steps[0]'(by decide +kernel)
def caps78_0 : List (ℕ×ℕ) := [(50870,6978),(51750,7088),(52800,7215),(53430,7299)]
theorem s78_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_0 := ClosedCusp.Dyadic236.Wheel.B78S0.paid

def s78_1 := job78.block.steps[1]'(by decide +kernel)
def caps78_1 : List (ℕ×ℕ) := [(49480,6802),(50220,6898),(51010,6999),(51920,7108),(52400,7168)]
theorem s78_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_1 := ClosedCusp.Dyadic236.Wheel.B78S1.paid

def s78_2 := job78.block.steps[2]'(by decide +kernel)
def caps78_2 : List (ℕ×ℕ) := [(48370,6653),(49230,6765),(50090,6882),(51010,6999)]
theorem s78_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_2 := ClosedCusp.Dyadic236.Wheel.B78S2.paid

def s78_3 := job78.block.steps[3]'(by decide +kernel)
def caps78_3 : List (ℕ×ℕ) := [(45780,6326),(46480,6413),(47250,6520),(47990,6601),(48930,6730),(49740,6837)]
theorem s78_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_3 := ClosedCusp.Dyadic236.Wheel.B78S3.paid

def s78_4 := job78.block.steps[4]'(by decide +kernel)
def caps78_4 : List (ℕ×ℕ) := [(43560,6038),(44170,6123),(44900,6212),(45690,6316),(46580,6427),(47270,6522)]
theorem s78_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_4 := ClosedCusp.Dyadic236.Wheel.B78S4.paid

def s78_5 := job78.block.steps[5]'(by decide +kernel)
def caps78_5 : List (ℕ×ℕ) := [(42400,5897),(43030,5976),(43560,6038),(44140,6120),(44960,6222)]
theorem s78_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_5 := ClosedCusp.Dyadic236.Wheel.B78S5.paid

def s78_6 := job78.block.steps[6]'(by decide +kernel)
def caps78_6 : List (ℕ×ℕ) := [(41290,5756),(41920,5826),(42520,5915),(43180,5999),(43770,6072)]
theorem s78_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_6 := ClosedCusp.Dyadic236.Wheel.B78S6.paid

def s78_7 := job78.block.steps[7]'(by decide +kernel)
def caps78_7 : List (ℕ×ℕ) := [(39170,5478),(39620,5541),(40180,5610),(40760,5689),(41400,5771),(42140,5862),(42650,5928)]
theorem s78_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_7 := ClosedCusp.Dyadic236.Wheel.B78S7.paid

def s78_8 := job78.block.steps[8]'(by decide +kernel)
def caps78_8 : List (ℕ×ℕ) := [(37240,5231),(37680,5288),(38140,5352),(38670,5415),(39240,5490),(39870,5574),(40500,5649)]
theorem s78_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_8 := ClosedCusp.Dyadic236.Wheel.B78S8.paid

def s78_9 := job78.block.steps[9]'(by decide +kernel)
def caps78_9 : List (ℕ×ℕ) := [(36160,5099),(36590,5146),(37090,5209),(37620,5277),(38140,5352),(38460,5387)]
theorem s78_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_9 := ClosedCusp.Dyadic236.Wheel.B78S9.paid

def s78_10 := job78.block.steps[10]'(by decide +kernel)
def caps78_10 : List (ℕ×ℕ) := [(35370,4988),(35730,5039),(36120,5094),(36590,5146),(37100,5212),(37490,5263)]
theorem s78_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_10 := ClosedCusp.Dyadic236.Wheel.B78S10.paid

def s78_11 := job78.block.steps[11]'(by decide +kernel)
def caps78_11 : List (ℕ×ℕ) := [(33520,4750),(33880,4789),(34240,4840),(34650,4889),(35110,4949),(35550,5013),(36020,5079),(36590,5146)]
theorem s78_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_11 := ClosedCusp.Dyadic236.Wheel.B78S11.paid

def s78_12 := job78.block.steps[12]'(by decide +kernel)
def caps78_12 : List (ℕ×ℕ) := [(31860,4536),(32160,4573),(32500,4615),(32890,4664),(33310,4722),(33780,4782),(34270,4844),(34730,4899)]
theorem s78_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_12 := ClosedCusp.Dyadic236.Wheel.B78S12.paid

def s78_13 := job78.block.steps[13]'(by decide +kernel)
def caps78_13 : List (ℕ×ℕ) := [(31030,4424),(31210,4445),(31470,4479),(31740,4520),(32030,4552),(32380,4602),(32710,4647),(33000,4681)]
theorem s78_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_13 := ClosedCusp.Dyadic236.Wheel.B78S13.paid

def s78_14 := job78.block.steps[14]'(by decide +kernel)
def caps78_14 : List (ℕ×ℕ) := [(30240,4322),(30470,4353),(30750,4387),(31090,4427),(31430,4474),(31770,4525),(32130,4569)]
theorem s78_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_14 := ClosedCusp.Dyadic236.Wheel.B78S14.paid

def s78_15 := job78.block.steps[15]'(by decide +kernel)
def caps78_15 : List (ℕ×ℕ) := [(28690,4123),(28840,4146),(29010,4164),(29260,4194),(29480,4228),(29790,4262),(30120,4305),(30450,4349),(30870,4402),(31330,4462)]
theorem s78_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_15 := ClosedCusp.Dyadic236.Wheel.B78S15.paid

def s78_16 := job78.block.steps[16]'(by decide +kernel)
def caps78_16 : List (ℕ×ℕ) := [(27270,3933),(27480,3960),(27690,3990),(27910,4018),(28230,4053),(28530,4099),(28830,4143),(29170,4181),(29550,4236),(29750,4256)]
theorem s78_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_16 := ClosedCusp.Dyadic236.Wheel.B78S16.paid

def s78_17 := job78.block.steps[17]'(by decide +kernel)
def caps78_17 : List (ℕ×ℕ) := [(26610,3837),(26820,3867),(27090,3903),(27330,3942),(27610,3977),(27910,4018),(28270,4061)]
theorem s78_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_17 := ClosedCusp.Dyadic236.Wheel.B78S17.paid

def s78_18 := job78.block.steps[18]'(by decide +kernel)
def caps78_18 : List (ℕ×ℕ) := [(26796,3789),(27580,3890)]
theorem s78_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_18 := ClosedCusp.Dyadic236.Wheel.B78S18.paid

theorem paid78 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job78.block.steps, PrimeHeightJob r job78 s := by
  intro s hs
  change s∈[s78_0,s78_1,s78_2,s78_3,s78_4,s78_5,s78_6,s78_7,s78_8,s78_9,s78_10,s78_11,s78_12,s78_13,s78_14,s78_15,s78_16,s78_17,s78_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s78_0_paid pe
  · exact s78_1_paid pe
  · exact s78_2_paid pe
  · exact s78_3_paid pe
  · exact s78_4_paid pe
  · exact s78_5_paid pe
  · exact s78_6_paid pe
  · exact s78_7_paid pe
  · exact s78_8_paid pe
  · exact s78_9_paid pe
  · exact s78_10_paid pe
  · exact s78_11_paid pe
  · exact s78_12_paid pe
  · exact s78_13_paid pe
  · exact s78_14_paid pe
  · exact s78_15_paid pe
  · exact s78_16_paid pe
  · exact s78_17_paid pe
  · exact s78_18_paid pe
#print axioms paid78
end
end ClosedCusp.Dyadic236.Exec
